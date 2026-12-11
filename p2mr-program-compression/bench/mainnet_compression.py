"""Measure the draft encoder on raw, confirmed mainnet transactions.

Usage: python3 bench/mainnet_compression.py /path/to/transaction.raw ...
The input files contain binary transaction serialization, not hex text.
"""

import ctypes as C
from hashlib import sha256
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory


class Span(C.Structure):
    _fields_ = [("data", C.c_void_p), ("len", C.c_size_t)]


class Encoder(C.Structure):
    _fields_ = [("positions", C.c_uint32 * 8192),
                ("previous", C.c_uint16 * 16384)]


class Decoder(C.Structure):
    _fields_ = [("input", Span), ("history", C.c_void_p),
                ("capacity", C.c_uint32), ("size", C.c_uint32),
                ("produced", C.c_uint32), ("pending", C.c_uint32),
                ("literal_size", C.c_uint32), ("distance", C.c_uint32),
                ("sequences", C.c_uint32), ("sequence_limit", C.c_uint32),
                ("cursor", C.c_size_t), ("match_code", C.c_uint8),
                ("phase", C.c_int)]


def compact(data, pos):
    marker = data[pos]
    if marker < 253:
        return marker, pos + 1
    width = {253: 2, 254: 4, 255: 8}[marker]
    return int.from_bytes(data[pos + 1:pos + 1 + width], "little"), pos + 1 + width


def compact_size(value):
    return 1 if value < 253 else 3 if value <= 65535 else 5 if value <= 0xffffffff else 9


def blob(data, pos):
    size, pos = compact(data, pos)
    end = pos + size
    assert end <= len(data)
    return data[pos:end], end


def transaction(raw):
    assert raw[4:6] == b"\0\1"
    count, pos = compact(raw, 6)
    prevouts = []
    for _ in range(count):
        prevouts.append((raw[pos:pos + 32][::-1].hex(),
                         int.from_bytes(raw[pos + 32:pos + 36], "little")))
        _, pos = blob(raw, pos + 36)
        pos += 4
    outputs, pos = compact(raw, pos)
    for _ in range(outputs):
        _, pos = blob(raw, pos + 8)
    base_end = pos
    witnesses = []
    for _ in range(count):
        start = pos
        items, pos = compact(raw, pos)
        stack = []
        for _ in range(items):
            item, pos = blob(raw, pos)
            stack.append(item)
        witnesses.append((stack, pos - start))
    assert pos + 4 == len(raw)
    stripped = raw[:4] + raw[6:base_end] + raw[pos:]
    txid = sha256(sha256(stripped).digest()).digest()[::-1].hex()
    wtxid = sha256(sha256(raw).digest()).digest()[::-1].hex()
    return txid, wtxid, 4 * len(stripped) + 2 + sum(w for _, w in witnesses), witnesses, prevouts


def framed(codec, program):
    scratch = Encoder()
    result = bytearray(len(program).to_bytes(4, "little") + b"\x0e")
    output = C.create_string_buffer(16384 + 4)
    history = C.create_string_buffer(16384)
    for start in range(0, len(program), 16384):
        block = program[start:start + 16384]
        source = C.create_string_buffer(block)
        written = codec.rs_lookback_frame(C.byref(scratch), Span(C.addressof(source), len(block)),
                                          output, len(output))
        assert 4 < written <= len(block) + 4
        record = output.raw[:written]
        result.extend(record)
        header = int.from_bytes(record[:4], "little")
        if header & 0x80000000:
            assert record[4:] == block
            continue
        payload = C.create_string_buffer(record[4:])
        decoder = Decoder()
        assert codec.rs_lz4_begin(C.byref(decoder), Span(C.addressof(payload), written - 4),
                                  len(block), history, len(history), 0xffffffff)
        decoded = bytearray()
        while decoder.phase != 3:
            part = Span()
            assert codec.rs_lz4_pull(C.byref(decoder), 16384, C.byref(part))
            decoded.extend(C.string_at(part.data, part.len))
        assert decoded == block
    return bytes(result)


def main(paths):
    root = Path(__file__).resolve().parent.parent
    with TemporaryDirectory() as directory:
        library = Path(directory) / "codec.so"
        subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-std=c11",
                        "-Wall", "-Wextra", "-Werror",
                        "-I", str(root / "native"), str(root / "native/lz4.c"),
                        str(root / "bench/decode_timing.c"),
                        "-o", str(library)], check=True)
        codec = C.CDLL(str(library))
        codec.rs_lookback_frame.restype = C.c_size_t
        codec.rs_lz4_begin.restype = C.c_bool
        codec.rs_lz4_pull.restype = C.c_bool
        codec.rs_time_batch.argtypes = [C.c_void_p, C.c_size_t, C.c_uint32]
        codec.rs_time_batch.restype = C.c_uint64
        for path in paths:
            txid, wtxid, weight, witnesses, prevouts = transaction(Path(path).read_bytes())
            print(f"{txid} wtxid={wtxid} original_weight={weight} inputs={len(witnesses)}")
            parents = {txid for txid, _ in prevouts}
            if len(parents) == 1:
                indexes = sorted(index for _, index in prevouts)
                print(f"  prevout_txid={next(iter(parents))} "
                      f"prevout_range={indexes[0]}..{indexes[-1]} "
                      f"consecutive={indexes == list(range(indexes[0], indexes[-1] + 1))}")
            encoded_total = 0
            raw_total = 0
            projected_weight = weight
            compressed_inputs = 0
            decode_ns_total = 0
            argument_profiles = {}
            for index, (stack, witness_size) in enumerate(witnesses):
                if len(stack) < 2 or len(stack[-1]) < 33 or (len(stack[-1]) - 33) % 32:
                    continue
                if stack[-1][0] & 0xfe != 0xc0:
                    continue
                program = stack[-2]
                arguments = len(stack) - 2
                argument_profiles[arguments] = argument_profiles.get(arguments, 0) + 1
                wire = framed(codec, program)
                encoded = len(wire)
                projected = (witness_size - 32 - len(program) - compact_size(len(program))
                             + encoded + compact_size(encoded))
                raw_total += len(program)
                encoded_total += encoded
                eligible = encoded < len(program) and len(program) <= 16 * projected
                selected_witness = projected if eligible else witness_size - 32
                projected_weight += selected_witness - witness_size
                timing = ""
                if eligible:
                    compressed_inputs += 1
                    item = C.create_string_buffer(wire)
                    assert codec.rs_time_batch(item, encoded, 64)
                    samples = [codec.rs_time_batch(item, encoded, 64)
                               for _ in range(31)]
                    assert all(samples)
                    pass_ns = median(samples) / 64
                    decode_ns_total += pass_ns
                    timing = f" decode_us={pass_ns / 1000:.3f}"
                if index in (0, 15) or len(witnesses) == 1:
                    print(f"  input={index} D={len(program)} E={encoded} "
                          f"W={witness_size} projected_W={selected_witness} "
                          f"eligible={eligible} sha256={sha256(program).hexdigest()}{timing}")
            print(f"  tapscript_decoded={raw_total} tapscript_encoded={encoded_total} "
                  f"compressed_inputs={compressed_inputs} projected_weight={projected_weight} "
                  f"sequential_decode_ms={decode_ns_total / 1_000_000:.3f}")
            print(f"  argument_profiles={sorted(argument_profiles.items())} "
                  f"argument_items={sum(n * count for n, count in argument_profiles.items())}")


if __name__ == "__main__":
    main(sys.argv[1:])
