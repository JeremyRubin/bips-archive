# P2MR program compression

[Proposal](../p2mr-program-compression.md) · [C codec API](native/lz4.h)

## Build and verify

Use the Lean toolchain pinned in `lean-toolchain`, Clang, a C compiler,
Make, and `nm`. The Lake project has no external package dependencies.

```sh
cd p2mr-program-compression
make check
```

`make proofs` checks the Lean modules. `make test` compiles the C codec,
checks the published frame vector and incremental decoding cases, and
audits allocator imports.

The scalar window helpers in `native/lz4_window.h` are generated from
[`LZ4Window.lean`](P2MRCompression/LZ4Window.lean) and call the local C
arithmetic in [`lz4_scalar.h`](native/lz4_scalar.h). After editing the Lean
source, run `python3 generate_lz4_window.py` to regenerate the header, or
add `--check` to compare it with the committed file.

## Native API

[`native/lz4.c`](native/lz4.c) implements the block codec exposed by
[`native/lz4.h`](native/lz4.h). `rs_lookback_frame` writes one frame
record into caller-owned output and uses a 64 KiB workspace for match
search. Invoke it on successive 16 KiB slices to build the deterministic
relay candidate.

For each compressed frame, call `rs_lz4_begin` with its payload and
decoded size. Call `rs_lz4_pull` until the decoder reaches `RS_LZ4_DONE`,
consuming each borrowed output span before the next call. The caller
can reuse a 16 KiB history ring across frames. Both paths use fixed
scratch space and make zero heap allocations.

The caller handles program-item framing, raw-frame access, encoded
and decoded size checks, and TapLeaf authentication under the proposal's
rules.

## Proofs

- [`LZ4Block`](P2MRCompression/LZ4Block.lean) defines the match-plan
  encoder and total decoder, and proves exact round trips for valid
  plans within the sequence budget.
- [`CSourceLZ4`](P2MRCompression/CSourceLZ4.lean) and
  [`CSourceLZ4Pull`](P2MRCompression/CSourceLZ4Pull.lean) use Clang to
  check the native decoder source and prove refinement to the Lean
  model for arbitrary positive pull sizes.
- [`ResourceLimits`](P2MRCompression/ResourceLimits.lean) proves the
  equivalence of the witness-derived expansion bound and its
  division-based form.

The round-trip proof assumes valid match choices. The source-linked
refinement proof covers the C block decoder, and the codec tests check
the canonical encoder's wire output against the draft vector.

## Tapscript hash and stack benchmark

From this directory, build and run the benchmark against a Bitcoin
Core v30.0 source tree and its CMake build configured in Release mode.

```sh
core_src=/path/to/bitcoin
core_build="$core_src/build"
cmake --build "$core_build" --target bitcoin_consensus bitcoin_crypto secp256k1
mkdir -p build
c++ -O2 -std=c++20 -I"$core_src/src" -I"$core_build/src" \
    bench/tapscript_hash.cpp \
    "$core_build/lib/libbitcoin_consensus.a" \
    "$core_build/lib/libbitcoin_crypto.a" \
    "$core_build/src/secp256k1/lib/libsecp256k1.a" -o build/tapscript-hash
./build/tapscript-hash
```

The benchmark reports the median time per three-opcode group in
Bitcoin Core's Tapscript interpreter, including the stack depth for
each case.

Run the same binary with `--serial-ripemd160` to time 213 consecutive
interpreter passes with three 520-byte initial stack items. Each group
uses `OP_3DUP` followed by three `OP_RIPEMD160 OP_DROP` pairs.

## BitVM2 mainnet case study

The [BitVM2 mainnet case study](resources/bitvm2-mainnet-case-study.md) compares
confirmed Claim, Challenge, Assert, and Disprove transactions with
hypothetical P2MR compressed spends. It includes the 30-input Assert
prototype, raw transaction IDs, measurement results, and reproduction
commands.
