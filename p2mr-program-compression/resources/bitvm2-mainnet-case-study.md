# Case study: compressing a BitVM2 mainnet dispute path

**Headline: A P2MR rebuild with compressed programs and 30 grouped
Assert inputs projects 80.3% less combined transaction weight** for
the confirmed Claim, Challenge, Assert, and Disprove sequence:
**5,435,553 → 1,071,822 WU**. Keeping the original 378-input layout
while compressing its programs already projects **76.7% less weight**.
These are projections for a newly constructed protocol, not changes to
the confirmed transactions or a signed P2MR transaction graph.
The largest single gain is Disprove: **3,954,000 → 380,027 WU**, a
**90.4% reduction** that puts its projected weight below Bitcoin
Core's 400,000-WU standard transaction weight limit.

| Transaction | Confirmed P2TR (WU) | P2MR, same input layout (WU) | P2MR, grouped Assert (WU) |
| --- | ---: | ---: | ---: |
| Claim | 65,640 | 65,640 | 5,776 |
| Challenge | 1,049 | 1,017 | 1,017 |
| Assert | 1,414,864 | 817,570 | 685,002 |
| Disprove | 3,954,000 | 380,027 | 380,027 |
| **Four-transaction total** | **5,435,553** | **1,264,254** | **1,071,822** |

The total sums four separate transactions on this challenged path.
The P2MR columns assume the same argument bytes and Merkle-path depths
unless the grouped layout changes them. The grouped Claim figure is an
output-width estimate. In the same-layout column, its input witness is
assumed to keep its original length. New commitments, signatures, and
fees must be constructed for either P2MR column.

## Where the scripts live

The confirmed [Claim](https://mempool.space/tx/6b096f35814cf26c3df031b22d91dfda56d25356f00c07d89cdebff71d4d147a)
creates 380 ordinary 34-byte Taproot outputs. [Assert](https://mempool.space/tx/32129c9ba93f5cf69fe135c3108f869b80b3370dbbcaf22ca33ed309cb08711f)
spends outputs 0 through 377. [Challenge](https://mempool.space/tx/49f3425b595304c4d79d0b890837c21c76c518df87ef403f99faeaa6a5d80581)
spends output 378 and another input. Assert creates one Taproot output;
[Disprove](https://mempool.space/tx/8ecfefd438a229c7cea10f6973f49d8bbe3a620fd557f7f2cb3658ac59510249)
spends it and reveals a 3,941,840-byte verifier script with a 321-byte
control block.

The Assert output commits to that large script through its Taproot
tree. Its bytes appear in the Disprove witness, not in the parent
output. Each Claim output spent by Assert reveals a smaller checking
leaf and one sibling hash. The unrevealed Claim leaves cannot be sized
from these transactions. The [BitVM2 paper](https://www.usenix.org/system/files/conference/usenixsecurity26/sec26_prepub_woll.pdf#page=13)
reports 379 possible Disprove scripts; these are separate from the 378
Assert input checks.
[BIP 341 script-path commitments](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#script-validation-rules)

## Compression with the original layout

The [P2MR program compression proposal](../../p2mr-program-compression.md)
commits to the decoded program and lets the witness carry a shorter
framed item. The table applies its 16 KiB frame encoder to the exact
mainnet Tapscript programs. `D` is decoded program size, `E` is the
framed item size, and `W` is the projected P2MR input witness after
selecting raw or framed form. It uses the same argument bytes and
Merkle-path depth. [BIP 360](https://github.com/bitcoin/bips/blob/master/bip-0360.mediawiki#script-validation)
omits the 32-byte internal key from each P2MR control block.

| Mainnet program | `D` (B) | `E` (B) | Selected | P2MR `W` (B) | `D / W` |
| --- | ---: | ---: | --- | ---: | ---: |
| Challenge input 0 | 69 | 78 | Raw | 237 | — |
| Assert input 0 | 4,679 | 1,801 | Framed | 3,466 | 1.35× |
| Assert input 15 | 2,503 | 1,010 | Framed | 1,938 | 1.29× |
| Disprove input 0 | 3,941,840 | 367,899 | Framed | 379,649 | 10.38× |

All 378 Assert programs select framed form and meet the proposed
16-fold `D / W` expansion bound. Challenge stays raw because its
framing is nine bytes longer than its program. The 3,941,840-byte
Disprove program also meets the proposal's 4,000,000-byte decoded
limit. Its projected witness is 379,649 bytes, versus 3,953,622 bytes
in the confirmed spend. The C codec round-tripped every program.

## A 30-input Assert layout

The 378 Assert witnesses contain fifteen checks with 137 arguments
and 363 checks with 73 arguments, for 28,554 separate initial-stack
items. Tapscript's 1,000-item stack limit rules out a single input,
but does not require 378. The original scripts total 978,774 decoded
bytes, below the proposal's per-program cap, and Assert fits below
Bitcoin's block weight limit.
[BIP 342 stack limits](https://github.com/bitcoin/bips/blob/master/bip-0342.mediawiki#resource-limits) ·
[BIP 141 block weight](https://github.com/bitcoin/bips/blob/master/bip-0141.mediawiki#block-size)

Every observed check starts with the same pubkey and
`OP_CHECKSIGVERIFY`, takes a 65-byte `SIGHASH_ALL` signature, consumes
its remaining arguments, and leaves true. The prototype uses one
fresh signature check per grouped input, executes the original bodies
in sequence, and inserts `OP_DROP` between bodies. It supplies each
body's arguments in reverse group order so the next body sees its own
arguments at the top of the stack.

Three grouped inputs each contain five 137-argument checks and four
73-argument checks. The remaining 27 inputs each contain thirteen
73-argument checks. The [reproduction script](../bench/grouped_assert.py)
replays all 378 original checks and then the 30 grouped programs with
the confirmed arguments. It checks the observed opcodes, commitment
hashes, element and combined stack limits, and a changed commitment
item that fails. The peak combined stack is 977 items. Signature
verification is stubbed because the new transaction must be signed.

The 30 new decoded programs total 967,290 bytes. Their selected framed
items total 354,220 bytes, and their projected P2MR witnesses total
679,868 bytes, including 33-byte control blocks. Every grouped program
meets the proposal's 16-fold bound; the largest `D / W` is 1.43×.
This gives the 685,002-WU Assert in the headline table. Keeping the
378-input layout gives 817,570 WU. Grouping therefore removes another
132,568 WU from Assert after compression.

Replacing Claim's 378 Assert outputs with 30 outputs of the same
43-byte serialized width, while retaining its other two outputs and
all non-output bytes, gives 5,776 WU:

```text
65,640 - 348 × 43 × 4 - 2 × 4 = 5,776 WU
```

The final eight units account for the shorter CompactSize output
count. This saves 59,864 WU in Claim. Grouping therefore saves
192,432 WU across Claim and Assert beyond the compressed 378-input
layout. The Assert output can commit to the same Disprove scripts and
Merkle tree, so this grouping does not combine the Disprove leaves.

## Validation time

Bitcoin Core v30.0 verified every input of the four confirmed mainnet
transactions with standard script flags. The table reports median
times from 31 warm passes on one Apple M4, built in Release mode with
Apple Clang 16. Each Core pass includes signature-hash precomputation
and input-script verification. The decoder column is the sum of median
C decoding times for the selected framed programs in that spend.

| Spend | Core script work (ms) | Framed-program decode (ms) |
| --- | ---: | ---: |
| Confirmed Claim | 0.06 | 0 |
| Confirmed Challenge | 0.07 | 0 |
| Confirmed Assert, 378 inputs | 75.5 | 0.20 |
| Grouped Assert prototype, 30 inputs | 59.8, signatures stubbed | 0.18 |
| Confirmed Disprove | 161 | 0.82 |

The confirmed path's Core input-script work totals about **0.24
seconds**. Decoding the compressed Assert and Disprove programs takes
about **1 millisecond** in total on this machine. The grouped Assert
figure runs its decoded scripts in Core's interpreter with one stubbed
signature check per input; it does not include real Schnorr checks.

These are measured components, not full P2MR validation times. The
Core benchmark excludes transaction parsing, UTXO lookup, and block
or mempool admission. The C decoder benchmark excludes TapLeaf hashing
and script execution. No implementation of the proposed P2MR
compression rules or signed rebuilt transaction graph exists to time
end to end. Execution of the decoded Disprove leaf is much costlier
than its decompression in this sample.

## Limits of the projection

The grouped Assert is still above Bitcoin Core v30.0's 400,000-WU
standard transaction weight limit. Its observed script bodies pass
the prototype's stack checks, but the full pre-signed graph, new
P2MR commitments, Schnorr signatures, and alternate Claim paths have
not been validated. The Disprove projection is a witness substitution
for the observed leaf. The confirmed P2TR spend establishes that the
original script executes; it does not validate proposed P2MR rules.
[Bitcoin Core policy](https://github.com/bitcoin/bitcoin/blob/v30.0/src/policy/policy.h)

The Disprove program contains no signature opcodes, so its smaller
witness does not exhaust Tapscript's `50 + W` signature budget. Each
sampled Assert program has one signature opcode and sufficient
projected witness size. A hypothetical charge of one unit per decoded
byte against `50 + W` would reject this Disprove candidate:
3,941,840 decoded bytes exceed its 379,699-unit allowance. The
proposal therefore keeps byte and signature-operation limits separate.

## Reproduce

From the `p2mr-program-compression` directory, download the binary
raw transactions and run both measurement scripts:

```sh
curl -L https://mempool.space/api/tx/6b096f35814cf26c3df031b22d91dfda56d25356f00c07d89cdebff71d4d147a/raw -o claim.raw
curl -L https://mempool.space/api/tx/49f3425b595304c4d79d0b890837c21c76c518df87ef403f99faeaa6a5d80581/raw -o challenge.raw
curl -L https://mempool.space/api/tx/32129c9ba93f5cf69fe135c3108f869b80b3370dbbcaf22ca33ed309cb08711f/raw -o assert.raw
curl -L https://mempool.space/api/tx/8ecfefd438a229c7cea10f6973f49d8bbe3a620fd557f7f2cb3658ac59510249/raw -o disprove.raw
python3 bench/mainnet_compression.py challenge.raw assert.raw disprove.raw
python3 bench/grouped_assert.py assert.raw claim.raw
```

To reproduce the Core script timings, use a Bitcoin Core v30.0 source
tree and fetch the two additional prevout transactions:

```sh
curl -L https://mempool.space/api/tx/a44053a2fef867a1b10e1d9d28d1aed8c8a2841fc408c50718ac377c845f4868/raw -o claim-parent.raw
curl -L https://mempool.space/api/tx/089fafc846afa011a618b6393de14614722adb4437d9ecaf8c7affa215a85998/raw -o challenge-parent.raw
core_src=/path/to/bitcoin-v30.0
core_build="$core_src/build"
cmake -S "$core_src" -B "$core_build" -DCMAKE_BUILD_TYPE=Release \
    -DBUILD_TESTS=OFF -DBUILD_GUI=OFF -DENABLE_WALLET=OFF \
    -DBUILD_DAEMON=OFF -DBUILD_BITCOIN_BIN=OFF -DBUILD_CLI=OFF \
    -DENABLE_IPC=OFF
cmake --build "$core_build" --target bitcoin_consensus bitcoin_crypto secp256k1
mkdir -p build
c++ -O2 -std=c++20 -I"$core_src/src" -I"$core_build/src" \
    bench/mainnet_validation.cpp \
    "$core_build/lib/libbitcoin_consensus.a" \
    "$core_build/lib/libbitcoin_crypto.a" \
    "$core_build/src/secp256k1/lib/libsecp256k1.a" \
    -o build/mainnet-validation
./build/mainnet-validation claim-parent.raw claim.raw \
    challenge-parent.raw challenge.raw assert.raw disprove.raw
```

The [BitVM2 paper](https://www.usenix.org/system/files/conference/usenixsecurity26/sec26_prepub_woll.pdf#page=17)
documents the mainnet sequence. The raw transactions' expected
wtxids, which commit to the measured witnesses, are:

| Transaction | Wtxid |
| --- | --- |
| Claim | `cc948479cd6c329ea7b23044c2d804943766af61e9baeacbef111f3810be3fce` |
| Challenge | `76d415f0c214bbcf307d4c207ef5f37cfa9af33789ad6ab12ee3d2cf0a1de49a` |
| Assert | `11d48e29460305b8979ea5b144b0228b1c8d08f3e8ff08d48d087bc0dbc1b3a3` |
| Disprove | `aefd76c6337c5af2f33bc428be2c2bb1cd1363cbecca47b164bf12a89ce73aad` |
