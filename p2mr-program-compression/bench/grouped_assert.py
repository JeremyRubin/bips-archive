"""Prototype grouped Assert spends from the confirmed mainnet witness.

This checks Script stack behavior with signature validation stubbed out:
grouped spends necessarily need new signatures and new Claim outputs.
"""

import ctypes as C
from hashlib import new, sha256
from pathlib import Path
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

from mainnet_compression import blob, compact, compact_size, framed, transaction


def number(value):
    assert len(value) <= 4
    if not value:
        return 0
    magnitude = int.from_bytes(value, "little")
    sign = magnitude & (0x80 << (8 * (len(value) - 1)))
    magnitude &= ~(0x80 << (8 * (len(value) - 1)))
    return -magnitude if sign else magnitude


def encode_number(value):
    if value == 0:
        return b""
    negative = value < 0
    value = abs(value)
    result = bytearray()
    while value:
        result.append(value & 255)
        value >>= 8
    if result[-1] & 128:
        result.append(128 if negative else 0)
    elif negative:
        result[-1] |= 128
    return bytes(result)


def truth(value):
    return any(byte != 0 for byte in value[:-1]) or (
        bool(value) and value[-1] not in (0, 128))


def hash160(value):
    return new("ripemd160", sha256(value).digest()).digest()


def evaluate(program, arguments):
    stack = list(arguments)
    alt = []
    branches = []
    peak = len(stack)
    signatures = 0
    assert all(len(item) <= 520 for item in stack)
    assert len(stack) <= 1000
    pos = 0
    while pos < len(program):
        op = program[pos]
        pos += 1
        data = None
        if 1 <= op <= 75:
            data = program[pos:pos + op]
            assert len(data) == op
            pos += op
        elif op == 76:
            size = program[pos]
            pos += 1
            data = program[pos:pos + size]
            pos += size
        elif op == 77:
            size = int.from_bytes(program[pos:pos + 2], "little")
            pos += 2
            data = program[pos:pos + size]
            pos += size
        elif op == 78:
            size = int.from_bytes(program[pos:pos + 4], "little")
            pos += 4
            data = program[pos:pos + size]
            pos += size
        active = all(branches)
        if op in (99, 100):
            if active:
                condition = stack.pop()
                assert condition in (b"", b"\x01")  # Tapscript MINIMALIF
                branches.append(truth(condition) if op == 99 else not truth(condition))
            else:
                branches.append(False)
        elif op == 103:
            assert branches
            parent = all(branches[:-1])
            branches[-1] = parent and not branches[-1]
        elif op == 104:
            assert branches
            branches.pop()
        elif not active:
            continue
        elif data is not None:
            assert len(data) <= 520
            stack.append(data)
        elif op == 0:
            stack.append(b"")
        elif 81 <= op <= 96:
            stack.append(encode_number(op - 80))
        elif op == 107:  # TOALTSTACK
            alt.append(stack.pop())
        elif op == 108:  # FROMALTSTACK
            stack.append(alt.pop())
        elif op == 109:  # 2DROP
            stack.pop()
            stack.pop()
        elif op == 110:  # 2DUP
            stack.extend(stack[-2:])
        elif op == 117:  # DROP
            stack.pop()
        elif op == 118:  # DUP
            stack.append(stack[-1])
        elif op == 121:  # PICK
            index = number(stack.pop())
            assert 0 <= index < len(stack)
            stack.append(stack[-index - 1])
        elif op == 125:  # TUCK
            stack.insert(len(stack) - 2, stack[-1])
        elif op == 136:  # EQUALVERIFY
            assert stack.pop() == stack.pop()
        elif op == 143:  # NEGATE
            stack.append(encode_number(-number(stack.pop())))
        elif op == 147:  # ADD
            a, b = number(stack.pop()), number(stack.pop())
            stack.append(encode_number(b + a))
        elif op == 148:  # SUB
            a, b = number(stack.pop()), number(stack.pop())
            stack.append(encode_number(b - a))
        elif op == 159:  # LESSTHAN
            a, b = number(stack.pop()), number(stack.pop())
            stack.append(encode_number(int(b < a)))
        elif op == 163:  # MIN
            a, b = number(stack.pop()), number(stack.pop())
            stack.append(encode_number(min(a, b)))
        elif op == 169:  # HASH160
            stack.append(hash160(stack.pop()))
        elif op == 173:  # CHECKSIGVERIFY
            key = stack.pop()
            signature = stack.pop()
            assert len(key) == 32 and len(signature) in (64, 65)
            assert len(signature) != 65 or signature[-1] != 0
            signatures += 1
        else:
            raise AssertionError(f"unsupported opcode {op:02x} at {pos - 1}")
        assert not stack or len(stack[-1]) <= 520
        peak = max(peak, len(stack) + len(alt))
        assert peak <= 1000, (peak, pos)
    assert not branches and not alt
    return stack, peak, signatures


def claim_projection(path):
    raw = Path(path).read_bytes()
    txid, wtxid, weight, _, _ = transaction(raw)
    assert txid == "6b096f35814cf26c3df031b22d91dfda56d25356f00c07d89cdebff71d4d147a"
    assert wtxid == "cc948479cd6c329ea7b23044c2d804943766af61e9baeacbef111f3810be3fce"
    inputs, pos = compact(raw, 6)
    for _ in range(inputs):
        _, pos = blob(raw, pos + 36)
        pos += 4
    outputs, pos = compact(raw, pos)
    assert outputs == 380
    for index in range(outputs):
        value = int.from_bytes(raw[pos:pos + 8], "little")
        script, pos = blob(raw, pos + 8)
        assert len(script) == 34 and script[:2] == b"\x51\x20"
        if index < 378:
            assert value == 39544
    new_outputs = outputs - 348
    # Remove 348 identical-width P2TR outputs. A P2MR output has the
    # same 34-byte scriptPubKey width under this draft.
    projection = weight - 348 * 43 * 4 - 4 * (
        compact_size(outputs) - compact_size(new_outputs))
    print(f"claim_outputs={outputs} claim_weight={weight} "
          f"grouped_claim_outputs={new_outputs} "
          f"grouped_claim_output_only_weight={projection}")


def main(assert_path, claim_path):
    claim_projection(claim_path)
    txid, wtxid, original_weight, witnesses, _ = transaction(Path(assert_path).read_bytes())
    assert txid == "32129c9ba93f5cf69fe135c3108f869b80b3370dbbcaf22ca33ed309cb08711f"
    assert wtxid == "11d48e29460305b8979ea5b144b0228b1c8d08f3e8ff08d48d087bc0dbc1b3a3"
    parts = [(stack[:-2], stack[-2]) for stack, _ in witnesses]
    for index, (args, script) in enumerate(parts):
        result, peak, sigs = evaluate(script, args)
        assert result == [b"\x01"], (index, result)
        assert sigs == 1
    print(f"original={len(parts)} all scripts consumed their own arguments")
    # Three mixed groups plus 27 narrow groups cover every original check.
    mixed = [parts[5 * i:5 * i + 5] + parts[15 + 4 * i:19 + 4 * i]
             for i in range(3)]
    mixed += [parts[i:i + 13] for i in range(27, len(parts), 13)]
    assert len(mixed) == 30 and sum(map(len, mixed)) == 378
    peaks = []
    for group in mixed:
        args, program = grouped_program(group)
        result, peak, sigs = evaluate(program, args)
        assert result == [b"\x01"] and sigs == 1
        peaks.append(peak)
    print(f"mixed inputs={len(mixed)} peak={max(peaks)} valid_stack=True")
    tampered, program = grouped_program(mixed[0])
    tampered[0] = b"\xff"
    try:
        result, _, _ = evaluate(program, tampered)
    except (AssertionError, IndexError):
        pass
    else:
        assert result != [b"\x01"], "modified commitment item unexpectedly passed"
    measure(mixed, original_weight, witnesses)


def grouped_program(group):
    # All 378 original scripts share this CHECKSIGVERIFY prefix and use
    # SIGHASH_ALL. A rebuilt spend needs one fresh signature per group.
    prefix = group[0][1][:34]
    assert all(script[:34] == prefix and len(args[-1]) == 65
               and args[-1][-1] == 1 for args, script in group)
    args = [item for original_args, _ in reversed(group)
            for item in original_args[:-1]] + [group[0][0][-1]]
    program = prefix + b"\x75".join(script[34:] for _, script in group)
    return args, program


def measure(groups, original_weight, witnesses):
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
        encoded_total = 0
        decoded_total = 0
        witness_total = 0
        max_ratio = 0
        decode_ns = 0
        for group in groups:
            args, program = grouped_program(group)
            wire = framed(codec, program)
            assert len(wire) < len(program)
            item = C.create_string_buffer(wire)
            assert codec.rs_time_batch(item, len(wire), 64)
            samples = [codec.rs_time_batch(item, len(wire), 64)
                       for _ in range(31)]
            assert all(samples)
            decode_ns += median(samples) / 64
            selected = wire
            witness = (compact_size(len(args) + 2)
                       + sum(compact_size(len(item)) + len(item) for item in args)
                       + compact_size(len(selected)) + len(selected)
                       + compact_size(33) + 33)
            assert len(program) <= 4_000_000
            assert len(program) <= 16 * witness
            encoded_total += len(selected)
            decoded_total += len(program)
            witness_total += witness
            max_ratio = max(max_ratio, len(program) / witness)
        old_witness_total = sum(size for _, size in witnesses)
        old_base = (original_weight - 2 - old_witness_total) // 4
        new_base = (old_base - len(witnesses) * 41 + len(groups) * 41
                    - compact_size(len(witnesses)) + compact_size(len(groups)))
        projected_weight = 4 * new_base + 2 + witness_total
        print(f"  decoded={decoded_total} selected_program_bytes={encoded_total} "
              f"witness_bytes={witness_total} max_D_over_W={max_ratio:.2f} "
              f"projected_weight={projected_weight} "
              f"sequential_decode_ms={decode_ns / 1_000_000:.3f}")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
