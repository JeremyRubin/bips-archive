```
  BIP: ?
  Layer: Consensus (soft fork)
  Title: Hash-Committed Program Compression for P2MR
  Authors: Jeremy Rubin <j@rubin.io>
  Status: Draft
  Type: Specification
  Assigned: ?
  License: BSD-3-Clause
  Requires: 360
```

## Abstract

This proposal allows Pay-to-Merkle-Root (P2MR) spends to carry leaf
programs as raw bytes or in independently decodable LZ4 frames.
The leaf commits to the decoded program, so relayers and miners can
change its encoding without changing the signature digest. Applying
the encoding rule in BIP 360's common authentication step makes it
available to every P2MR leaf version. A separate hash-in-leaf version
provides a deployment path after BIP 360 activation.

**Deployment disclaimer. This is a proposed extension to BIP 360. The
hash-in-leaf construction requires activation of the new leaf rules.
Funding these leaves before activation can expose funds to spends that
bypass the intended script checks. The digest-omitting variant changes
Merkle authentication and requires coordination before BIP 360
activates.**
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Copyright

This document is licensed under the BSD-3-Clause license.

## Motivation

P2MR uses Taproot-style script leaves: each TapLeaf hash commits to
its version and exact program bytes, and the output commits to the
Merkle tree. The principal goal of
this proposal is to preserve that leaf and its Tapscript program when
a spender compresses the witness. Wallets and protocols can construct
ordinary P2MR script trees and reason about their scripts without
choosing a compression format at funding time. Raw and compressed
witnesses then authenticate the same leaf and use the same signature
digest for that P2MR spend.

Large verifier scripts often compress well, but small or incompressible
scripts can grow when framed. A raw program item keeps those scripts
usable without extra encoding overhead. The [rationale](#why-the-same-leaf-accepts-raw-and-compressed-programs)
explains the compatibility and canonicalization tradeoffs.

A [BitVM2 mainnet case study](p2mr-program-compression/resources/bitvm2-mainnet-case-study.md)
measures the effect on a confirmed dispute path.

## Specification

### Encoding before leaf-version dispatch

**This construction requires a change to BIP 360 before activation.
See [Backward Compatibility](#backward-compatibility).**

The witness keeps the ordinary BIP 360 shape. Apply the BIP 360 annex
and control-block checks. Let `v` be the leaf version from the control
block and `X` the supplied leaf item.

1. Compute the ordinary TapLeaf hash of `X` using `v` and check its
   Merkle path. If the path authenticates, set `P = X`.
2. If the path fails to authenticate, apply the
   [resource limits](#resource-limits) and decode `X` using the
   [compressed program format](#compressed-program-format). Stream
   the decoded program `P` into the ordinary TapLeaf hash using `v`
   and check the same path. Fail if decoding or authentication fails.
3. Apply the leaf-version rules for `v` to the authenticated `P`.
   Pass the validated encoding form, raw or compressed, to those
   rules along with `P`.

```text
tapleaf_hash = TaggedHash("TapLeaf", v || CompactSize(len(P)) || P)
witness = [arguments..., X, control_block, optional annex]
```

The compressed header provides the decoded length before hashing.
Authentication precedes dispatch for every leaf version, including
unassigned versions and depth-zero spends. The signature digest,
control block and output commitment are identical across encodings of
the same leaf.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

### Compressed program format

Use this framing when the validation rules select the compressed form.

| Field | Encoding |
| --- | --- |
| Decoded size `D` | Four bytes, unsigned little-endian |
| Frame exponent `s` | One byte, either 14, 15 or 16 |
| Frames | Exactly `ceil(D / 2^s)` records in decoded order |

This is a fixed LZ4 format, with no codec version byte. The ordinary
TapLeaf check first determines whether `X` is the raw program. If it
does not authenticate, validation tries this one compressed format.
Accepting another codec for the same committed leaf later would expand
consensus validity, so an unknown codec byte would not provide a soft
fork upgrade path. A future codec needs a separate consensus design.

Each frame starts with a four-byte little-endian word. Bit 31 selects
a raw frame. The low 31 bits give the nonzero payload length. A raw
payload contains the frame's exact decoded bytes. A compressed payload
is one LZ4 block with fresh history and a maximum match distance of
16 KiB, further limited by the bytes already decoded in that frame.
Overlapping matches copy from bytes as they are produced. Each frame
produces exactly `2^s` bytes, except for a short final frame if needed.

A compressed block ends with a literal-only sequence. A match can start
only with at least 12 decoded bytes remaining, and must leave at least
five for final literals. The final sequence's match nibble is ignored.
Reject invalid sizes or distances, truncated records,
and any trailing bytes. The total decoded size must equal `D`.
[LZ4 block format](https://github.com/lz4/lz4/blob/dev/doc/lz4_Block_format.md)

### Fixed-memory decoding

After checking the size bounds, read frame records in order and derive
each frame's decoded length from `D` and `s`. Feed raw frame bytes
directly to the hash. For a compressed frame, call `rs_lz4_begin`
with its payload and declared decoded length, then call `rs_lz4_pull`
until `RS_LZ4_DONE`. Feed each returned span to the hash or forward
parser before pulling again. The caller can reuse one 16 KiB history
ring for every frame, including 32 and 64 KiB frames. Check the exact
frame count and the end of the encoded item before accepting its digest.
[C codec API](p2mr-program-compression/native/lz4.h)

A streaming Tapscript implementation can scan for `OP_SUCCESSx` during
authentication and use the scan result after the entire leaf
authenticates. If execution is required, it can replay the frames once
in order. Implementations that retain the decoded script can reuse it
for both steps. The memory bound above covers decoding scratch; the
interpreter still owns its stack and operand storage.

For a leaf with backward reads, a reader can index up to 245 frame
offsets and use one `2^s`-byte decoded frame as both the resident cache
and match history. A leaf that uses repeated refills during execution
needs work accounting for those refills. The P2MR size bound covers
one forward decode and holds independently of the reader's cache.

### Resource limits

Each physical witness byte, including the compressed payload and its
framing, counts as one weight unit under BIP 141.
[BIP 141](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

Before decoding a compressed item `X`, require `len(X) < D`.
`len(X)` counts every byte of the item, including the framing header
and all frame records.

Let `W` be the actual serialized size of this input's witness, including
the item count, length prefixes and annex. Before decoding, also
require `D <= min(4,000,000, 16 * W)`. The factor 16 is provisional
and can be adjusted before this BIP is adopted based on validation
benchmarks.

The expansion bound governs decoding. After authentication, apply the
leaf version's execution rules and budget to the decoded program.
Use the actual serialized sizes for budgets based on witness size or
transaction weight. Tapscript retains its `50 + W` budget. A future
leaf version may require compression and therefore needs an encoding
that meets the strict size bound.
[BIP 342 signature-operation budget](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

### Deterministic relay

Apply the [resource limits](#resource-limits) before decoding a
compressed item received for unconfirmed transaction relay.

Relayers normalize each input covered by the encoding rules to one
program item while preserving the rest of the transaction and witness.
First construct the framed candidate below. Use it only if it is shorter
than `P` and the spend passes consensus checks with that witness.
Otherwise try `P` verbatim. Relay requires the selected form to pass
validation, including the decoded size and execution budgets at its
own witness size.

#### Framed candidate

Split `P` into 16 KiB frames (`s = 14`). Compress each frame separately
with the algorithm below. Store a compressed frame only when its LZ4
payload is shorter than the raw frame. Write the selected frame records
in order after the framing header.

Start each frame with empty buckets. At offset `p`, let `word` be the
four-byte little-endian value at `p`. The bucket number is
`(word * 2654435761 mod 2^32) >> 19`. A bucket holds its eight most
recent offsets, newest first.

1. Start at offset zero. Where at least 12 bytes remain, try the
   offsets in the current bucket as match starts. A candidate must
   have the same four-byte word and be within 16 KiB. Extend each
   match as far as the bytes agree, leaving at least five bytes at the
   end of the frame. Choose the longest match, with the closest offset
   winning ties.
2. With a match, emit the pending literals followed by the match.
   Insert every offset covered by the match into its own bucket, in
   increasing order, then resume at the first byte after the match.
   Without a match, insert the current offset, keep the byte as a
   pending literal, and advance one byte.
3. Emit the bytes from the first pending literal to the end of the
   frame as the final literal-only sequence, using a zero match nibble.

During the ordered decode, a relayer can feed the same decoded bytes to
the hash and to the canonical encoder in 16 KiB ranges. A larger incoming
frame supplies several ranges. If raw wins, the relayer can borrow the
original raw item, reuse the decoded bytes, or replay the bounded
forward decode once to write the outgoing item. Finish checking the
received framing and hash before using the result.

Run consensus and policy checks on the normalized transaction before
admission. Store, announce and serve it under its actual wtxid.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

#### Peer policy

A node enforcing canonical encoding on a peer connection may
disconnect a peer that relays an unconfirmed transaction with a
noncanonical program item. Compare against the result of the full
selection rule above, including its raw fallback. This is optional
transaction relay policy. Block download and compact-block
reconstruction use the mined witness and the consensus encoding rules.
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

## Rationale

### Why the same leaf accepts raw and compressed programs

Preserving the ordinary TapLeaf commitment is the main design choice.
A P2MR script tree can commit to program `P` without knowing
whether a later witness will carry `P` verbatim or in compressed form.
The control path, leaf version, executed program, and signature digest
remain tied to `P`. This reuses Taproot-style script construction and
Tapscript tooling; it does not make already-funded P2TR outputs
compressible.

LZ4 permits many encodings of the same program. Requiring one encoded
form in consensus would mean specifying a unique encoder and checking
its output during validation, including match choices, frame choices,
and raw fallback. Such a rule is possible, but it makes the encoder
part of consensus and removes the freedom to choose a different valid
transport encoding. The deterministic encoder in this draft is relay
policy; consensus authenticates the decoded `P` and accepts any valid
encoding that meets the resource limits.

No lossless encoding can shorten every possible program. Framing also
adds bytes to small scripts. The common rule therefore accepts `P`
verbatim and only permits a compressed item when it is strictly shorter
than `P`. Moreover, a shorter witness can have too little Tapscript
signature-operation budget, so relay falls back to raw when its
compressed candidate would fail validation.

If compatibility with ordinary P2MR leaves were not the goal, the
[opt-in hash leaf](#opt-in-hash-leaf) would be a more direct design:
a new leaf version could commit to a program hash and define its own
raw or compressed witness item. That changes the leaf commitment and
requires wallets and protocols to adopt the new leaf format, including
its extra witness item. It can activate after BIP 360 rather than
changing BIP 360's common authentication rule before activation.

### Decompression and execution costs

Requiring a strict size reduction reserves decompression work for
encodings that save witness weight.

For the compressed inputs `i` in a block, let `D_i` be each declared
decoded length and `W_i` its serialized witness size. Those witnesses
are disjoint, and each of their bytes contributes one weight unit.
[BIP 141 block weight](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

```text
sum_i D_i <= 16 * sum_i W_i <= 16 * block_weight
          <= 16 * 4,000,000 = 64,000,000 bytes
```

A forward replay for execution can decompress up to that volume again.
A 4 MB per-program cap alone can admit many decompressions in one block.
Tapscript charges signature operations with non-empty signatures,
while ordinary opcodes and parsing incur no per-operation debit.
An unassigned leaf version can also succeed without execution charges.
A block-wide decoded-byte budget could replace the per-input ratio
and permit higher compression ratios when sufficient block budget
remains.
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

The common encoding rule uses actual witness size to preserve the
Tapscript budget of `50 + W`. Each executed signature opcode with a
nonempty signature consumes 50 units, including every secp256k1
Schnorr verification. Thus the number of signature checks is bounded
by the serialized witness size even if the program compresses well.
The serialized input outside the witness costs at least 164 WU,
covering the 50-unit allowance per input and bounding Tapscript's
block-wide signature checks by `block_weight / 50`. Compression can
leave fewer signature operations funded, so canonical relay falls
back to raw when the compressed input fails that budget. The separate
hash leaf has an encoding-independent execution budget from activation.
[BIP 342 signature-operation budget](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

### Tapscript hash measurements

Bitcoin Core v30.0's Tapscript interpreter ran 100,000 repetitions of
`OP_DUP <hash opcode> OP_DROP` per sample with one 520-byte initial
stack item. The baseline used three `OP_NOP`s per group. The table
gives medians across 31 passes on one Apple M4 thread, built with Apple
Clang 16 at `-O2` and with ARM SHA256 acceleration enabled. The timer
covers script execution, including stack operations and allocations.
[Benchmark and build instructions](p2mr-program-compression/README.md#tapscript-hash-and-stack-benchmark) ·
[Bitcoin Core interpreter](https://github.com/bitcoin/bitcoin/blob/v30.0/src/script/interpreter.cpp)

| Operation | Median time per group (ns) |
| --- | ---: |
| Three `OP_NOP`s | 16.9 |
| `OP_SHA1` | 1,296.9 |
| `OP_RIPEMD160` | 1,959.1 |
| `OP_SHA256` | 695.9 |
| `OP_HASH160` | 910.7 |
| `OP_HASH256` | 767.0 |

The serial benchmark uses `OP_3DUP` followed by three
`OP_RIPEMD160 OP_DROP` pairs. Each seven-byte group hashes copies of
three 520-byte stack items and leaves the originals for the next
group. It executes 28.6% more hash calls per decoded byte than the
three-byte `OP_DUP OP_RIPEMD160 OP_DROP` group.

Over 213 serial passes in the local interpreter, both patterns ran
63,900,426 decoded script bytes. The `OP_3DUP` run executed 27,385,623
hashes in 53.01 seconds on the same Apple M4. The earlier `OP_DUP` run
executed 21,300,000 hashes in 42.18 seconds. Both patterns consume zero
sigop budget. The 16× expansion factor bounds decoded bytes and can
also multiply the amount of uncharged execution per unit of block
weight.[^p2mr-script-metering]
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

### Tapscript stack measurements

The same interpreter benchmark ran 100,000 groups of
`OP_DEPTH OP_1SUB OP_ROLL` per pass with 520-byte stack items. Each
group moves the bottom item to the top and restores the initial
depth. The deepest starting stack is 999 items because `OP_DEPTH`
temporarily pushes an extra item. The table reports medians across
31 passes, including each script's final stack cleanup.
[Bitcoin Core interpreter](https://github.com/bitcoin/bitcoin/blob/v30.0/src/script/interpreter.cpp) ·
[BIP 342 stack limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

| Initial stack items | Median time per group (ns) |
| ---: | ---: |
| 1 | 212.3 |
| 100 | 365.6 |
| 999 | 1,545.7 |

At three decoded bytes per group, the 64 MB decoded-byte ceiling
allows at most 21.33 million groups. At the measured 999-item rate,
that corresponds to about 33 seconds of serial execution. A script
can build a deep stack from a smaller set of witness items.

### Witness malleability

Alternate program encodings converge on one relay wtxid when all
other transaction and witness fields match. Miners can try other
encodings during block assembly and revalidate the selected witness.
Mining a different wtxid can reduce compact-block reconstruction hits
at peers that hold the canonical variant.
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki) ·
[BIP 152](https://github.com/bitcoin/bips/blob/master/bip-0152.mediawiki#specification-for-version-2)

A malicious relayer can change the witness weight or supply a bad
encoding and make that variant invalid. A peer can already do the same
by editing a signature. In either case the altered witness has a
different wtxid and leaves the original transaction available for relay.
[BIP 141 transaction IDs](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#transaction-id) ·
[BIP 339](https://github.com/bitcoin/bips/blob/master/bip-0339.mediawiki)

## Verification

The [standalone codec package](p2mr-program-compression/README.md)
contains the C encoder and decoder, their Lean models and proofs, and
build instructions. The C codec uses caller-owned storage.

Lean proves that the LZ4 match-plan encoder and block decoder round-trip
every valid plan that describes the input and fits the sequence budget.
This includes overlapping matches. The canonical match-search heuristic
has the separate obligation of finding a valid plan.
[Encoder and decoder round-trip proof](p2mr-program-compression/P2MRCompression/LZ4Block.lean#L437)

A source-linked Lean refinement proof connects the native C decoder to
the same block model. On disjoint buffers that meet the decoder's size
requirements, every schedule of positive pull limits terminates with
the model's exact output or rejection. Composing the proofs establishes
the round trip through the native C decoder for every valid match plan.
Codec tests cover the draft's frame vector, incremental pulls, and
malformed inputs.
[Native C codec](p2mr-program-compression/native/lz4.c) ·
[C decoder refinement](p2mr-program-compression/P2MRCompression/CSourceLZ4Pull.lean#L663) ·
[C decoder round trip](p2mr-program-compression/P2MRCompression/CSourceLZ4Pull.lean#L744)

## Backward Compatibility

Raw P2MR spends retain their leaf commitment and execution rules under
the common encoding rule. Once literal-leaf authentication is active,
accepting a witness that opens the committed root only after
decompression expands consensus validity. Co-deployment with BIP 360
is therefore required for the common encoding rule.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Security Considerations

### Commitment and activation

The commitment is to the complete decoded program and its leaf version.
Under the common rule, validation must finish decoding and authenticate
the resulting TapLeaf before leaf-version dispatch. Under the separate
hash leaf, it must first authenticate the leaf item and then check the
complete decoded program against its SHA256 commitment before inner
version dispatch. Both orderings include unassigned versions and
Tapscript's early-success opcodes. Accepting a partial frame or
dispatching before the final hash check would let a witness execute
bytes other than the committed program. An attacker who supplies a
different fully authenticated program would need a collision or second
preimage in TapLeaf hashing, or in the inner SHA256 commitment of the
separate hash leaf.

The common rule expands the set of witnesses that can open a BIP 360
leaf, so it requires coordination before BIP 360 activation. The
separate hash leaf must activate before wallets fund it: an unassigned
leaf version otherwise follows the upgrade convention and can be spent
without the intended program checks. These are consensus deployment
requirements, not relay policy choices.

### Validation resource exhaustion

An attacker controls the declared decoded size, frame
records, and witness weight. Before decoding, reject a framed item
unless its complete encoded length is less than `D` and
`D <= min(4,000,000, 16 * W)`. Validate each frame's exact decoded
length, bounded match distance, record count, and end of item before
accepting the commitment. The 16-fold bound limits all decoded
programs in a maximally weighted block to 64 MB. A streaming decoder
uses a fixed 16 KiB history ring; it must not allocate `D` bytes from
an unauthenticated header. Forward replay during execution can add
another full decode.

This byte bound does not by itself bound Tapscript execution time.
Ordinary hash and stack opcodes consume no signature-operation budget.
The constructed `OP_DEPTH OP_1SUB OP_ROLL` example above projects
about 33 seconds of serial work at the 64 MB decoded-byte ceiling on
the measured Apple M4. That is an extrapolation, not a measured block.
The 16-fold factor and any additional execution meter need validation
benchmarks before activation; the optional meter in the footnote is
not part of this draft's consensus rules.

### Witness malleability and relay

Re-encoding a committed program changes witness weight and wtxid, and
can therefore change whether its execution budget passes. A relayer
must validate the complete normalized witness at its actual size.
The same program remains bound by the leaf hash and signatures, so
encoding changes cannot authorize a different program. A peer can
make one witness variant invalid by changing its encoding, just as it
can by changing a signature. That can disrupt propagation of that
variant; the valid original retains its own wtxid. A different valid
encoding mined in a block can reduce compact-block reconstruction hits.

## Alternatives

### Explicit control-block encoding bit

**This alternative requires a change to BIP 360 before activation.**

Use the low bit of the control byte to select the program encoding
before authentication. The leaf version remains `v = c[0] & 0xfe`.

| `c[0] & 1` | Supplied leaf item `X` |
| --- | --- |
| `1` | Raw program. Set `P = X`. |
| `0` | Compressed program. Apply the [resource limits](#resource-limits) and decode the [framed item](#compressed-program-format) to `P`. |

Keep the BIP 360 annex parsing and control-block length checks. After
annex removal, reject `0x50` as a control byte. This reserves the annex
marker and leaves `0x51` as the raw control byte for leaf version
`0x50`.

Compute the ordinary TapLeaf hash of `P` with version `v` and
authenticate it with the control block's Merkle path. Fail the input
on a decoding error or a Merkle root mismatch. Dispatch to the rules
for `v` after authentication. For the depth-zero Tapscript vector
below, the control block is `c1` for the raw item and `c0` for the
compressed item. Both open the same root.

The flag adds zero witness bytes and preserves existing raw P2MR
commitments. Explicit selection gives each input one TapLeaf hash
and one Merkle-path check and simplifies reasoning about validation.
When changing the encoding, relayers and miners update the bit and
the program item together. The unchanged leaf version, decoded program
and annex preserve the Tapscript signature digest.

The trial-authentication construction preserves BIP 360's always-odd
control byte, which helps catch implementations that forget to mask
the low bit when extracting the leaf version. It also permits
compression for leaf version `0x50` with control byte `0x51`.
[BIP 360 script validation and control-byte rationale](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

### Opt-in hash leaf

As an alternative to changing BIP 360 before activation, assign a new
P2MR leaf version, `V_PROGRAM_HASH`. A wallet opts in by choosing this
version.
This leaf uses ordinary BIP 360 Merkle authentication. Its execution
rules can activate in a subsequent soft fork, after BIP 360. The leaf
version is not assigned in this draft, and wallets must wait for its
rules to activate before funding it.

Ordinary P2MR leaves continue to carry their script bytes. An opted-in
leaf commits to the script's execution version `v` and to the hash `H`
of its exact uncompressed bytes `P`. The spender can still supply `P`
verbatim, with zero encoding overhead inside the program item.
An ordinary leaf saves the extra commitment item for scripts that gain
little from compression.

```text
H = SHA256(P)
leaf_item = v || H
tapleaf_hash = TaggedHash("TapLeaf", V_PROGRAM_HASH || 0x21 || leaf_item)
witness = [arguments..., X, leaf_item, control_block, optional annex]
```

`0x21` encodes the 33-byte leaf item length. `X` is the supplied
program item. After annex removal, require at least three witness items
and a 33-byte leaf item. Apply the ordinary BIP 360 control-block and
Merkle-path rules to authenticate it at every depth. The authenticated
`v` must be even and distinct from `0x50` and `V_PROGRAM_HASH`.
Only the preceding arguments form the execution stack.

After authenticating the leaf item, hash `X`. If `SHA256(X) == H`,
use `X` verbatim, regardless of its first byte. On a mismatch, apply the
[resource limits](#resource-limits) and decode `X` using the
[compressed program format](#compressed-program-format). Stream the
output into SHA256. Require the decoded digest to equal `H` and the
decoder to finish successfully before applying the rules for `v`,
including any early-success rules. A malformed encoding or a second
digest mismatch fails the input.

Initially, `v = 0xc0` selects Tapscript. For an unassigned inner
version, validation succeeds after the commitment and decoding checks,
following the P2MR upgrade convention. Script positions refer to the
decoded program. For a witness-derived execution budget, use the
serialized size of the witness with `X` replaced by an empty item.
For Tapscript signatures, the sighash extension uses the outer
`tapleaf_hash` above and the code separator position in `P`. The same
signature therefore authorizes every valid transport encoding of `P`.
[BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation) ·
[BIP 342](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#common-signature-message-extension)

### Relay selection with a minimum witness size

The two-candidate relay rule can miss a valid intermediate encoding.
For a constructed 4,000,000-byte program of 3,999,999 `OP_NOP`s and
one `OP_TRUE`, assume a depth-zero common Tapscript leaf with no
arguments or annex. The frame encoder produces 19,304 bytes, for a
witness of 19,310 bytes. The 16× bound requires at least 250,000
witness bytes. The verbatim program alone
would use the entire block weight limit. Storing the first fifteen
16 KiB frames raw produces a 263,939-byte framed item and a
263,947-byte witness, which meets the encoding limits.
[BIP 141 block weight](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

As an alternative, relay could select frames deterministically to meet
a minimum serialized witness size. Under the common Tapscript rules,
let `N_sigops` count the executed signature opcodes with nonempty
signatures on the successful execution path.

```text
W_min = max(ceil(D / 16), 50 * N_sigops - 50)
```

The first term applies to all compressed leaves. The second comes
from the common Tapscript execution budget. One selection strategy
would replace compressed frames with raw frames in program order
until the serialized witness reaches this minimum. The resulting item
must still be shorter than the decoded program, and the transaction
must pass consensus and relay checks.
[BIP 342 resource limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits)

A script author can instead add incompressible literal pushes followed
by `OP_DROP` before committing to a Tapscript leaf. For example, adding
240 pseudorandom 520-byte pushes and drops before the final `OP_TRUE`
of a 2,000,000-byte NOP program grew it to 2,125,760 decoded bytes and
135,477 framed bytes, which meets the expansion bound. The literal
stream is the SHAKE256 output for `P2MR padding illustration`. Padding
consumes decoded space and changes the leaf commitment.

A signer can also supply a witness annex where relay policy permits it.
An annex increases `W` with the same leaf commitment, and signatures
commit to the annex. Switching frames to raw lets relay adjust the
encoding of an existing spend with the same program, annex and
signatures.
[BIP 360 script validation](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)

## Test Vectors

Let `P` be 31 `OP_NOP` bytes (`61`) followed by `OP_TRUE` (`51`).
The raw item is exactly `P`. The compressed item is
`20000000 0e 0b000000 1f61010007506161616151`. The block emits
one literal, a 26-byte distance-one match, and five final literals.
The framed item is the canonical relay encoding for this program.

Under the common encoding rule, use the one-byte control block `c1`
for a depth-zero Tapscript leaf. Both items open the same root and the
raw and compressed witnesses weigh 36 and 24 WU with no arguments or
annex.

```text
TapLeaf = 93479595b5c48351c9bb1d9aa446c427cfb7024400e4de5aa25f3075519b1d1a
```

For the separate hash leaf, use `ee` as the illustrative outer version
and `c0` as the inner version.

```text
H       = 34498fb521d4d121e3c3f268dc1370336928a804a06830bb3fa54ce8dc2f9317
TapLeaf = cf3afa966d3b16617f9eae8e8aa6581afc3c41b3ecb8c72861d3abfcfcd8a840
```

At depth zero with no arguments or annex, the raw and compressed
witnesses weigh 70 and 58 WU and authenticate the same leaf. Both
scripts end with a true stack value. Changing the final literal in the
compressed payload to `52` still produces a well-formed block, but the
decoded program fails its digest check.

A single raw frame of `P` (`20000000 0e 20000080` followed by
`P`) makes a 41-byte framed item. Consensus rejects it before decoding
because the item exceeds the declared decoded size of 32 bytes.

[^p2mr-script-metering]: **Option for Metering Script Leaves under P2MR for DoS Protection**.
    Under the common encoding rule, compressed Tapscript leaves could
    charge expensive opcodes such as `OP_RIPEMD160` against the same
    `50 + W` budget as signatures, where `W` is the serialized input
    witness size. Execution would fail when a charge exceeds the
    remaining budget. Validation benchmarks could guide opcode costs.
    For example, a charge of 1 unit per `OP_RIPEMD160` would cap metered
    calls at 4,000,000 per block, and 16 units would cap them at 250,000.
    At the measured serial rate, these ceilings correspond to about
    7.74 and 0.48 seconds of execution, respectively.

    A flat alternative would charge one unit for every executed opcode
    in compressed Tapscript, including pushes, plus the existing 50-unit
    charges for signature checks. BIP 342's `OP_SUCCESSx` check would
    still precede execution. Raw spends would follow the existing
    rules. With `N` executed opcodes and `S` charged signature checks,
    the minimum witness size for the compressed form would be
    `max(ceil(D / 16), N + 50 * S - 50)`. This can require a larger
    witness or a raw encoding for opcode-dense scripts. The block budget
    could fund at most 4,000,000 metered opcodes, corresponding to about
    2.06 seconds at the measured rate for the three-opcode
    `OP_DEPTH OP_1SUB OP_ROLL` sequence.
    [BitVM2 mainnet case study](p2mr-program-compression/resources/bitvm2-mainnet-case-study.md)
