"""Check Base64 tails, alternate alphabets, bounded writes and refused tables."""
import argparse
import base64
import ctypes as C
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
BYTE = C.c_uint8
WORD = C.c_uint64
BUFFER = [C.POINTER(BYTE), WORD]


def view(data):
    return (BYTE * max(1, len(data)))(*data)


def build(directory, native, runtime, cc):
    files = []
    source = CORE / "std/base64.vive"
    env = os.environ | {"VIVE_STD": str(runtime.parent / "std")}
    for procedure in ("base64_encode", "base64_decode_prefix", "base64_write_quad"):
        path = directory / (procedure + ".c")
        with path.open("w") as generated:
            subprocess.run([native, "export", source, procedure, "vive_" + procedure],
                           stdout=generated, env=env, check=True)
        files.append(path)
    target = directory / "base64.so"
    subprocess.run([cc, "-shared", "-fPIC", "-O3", "-I", runtime, *files, "-o", target], check=True)
    library = C.CDLL(str(target))
    encode = library.vive_base64_encode
    decode = library.vive_base64_decode_prefix
    for function, outputs in ((encode, 1), (decode, 2)):
        function.argtypes = BUFFER * 3 + [C.POINTER(WORD)] * outputs
        function.restype = C.c_bool
    quad = library.vive_base64_write_quad
    quad.argtypes = BUFFER + [WORD] + BUFFER + [WORD]
    quad.restype = C.c_bool
    return encode, decode, quad


def encode_case(encode, data, alphabet, expected, size):
    dst = view(bytes([0xb2]) * (size + 2))
    count = WORD(0x99)
    ok = encode(view(data), len(data), dst, size, view(alphabet), len(alphabet), C.byref(count))
    assert ok == (size >= len(expected))
    written = expected if ok else b""
    assert bytes(dst) == written + bytes([0xb2]) * (len(dst) - len(written))
    assert count.value == (len(expected) if ok else 0x99)


def decode_case(decode, text, table, expected, size):
    dst = view(bytes([0x6a]) * (size + 2))
    consumed, written = WORD(), WORD()
    assert decode(view(text), len(text), dst, size, view(table), len(table),
                  C.byref(consumed), C.byref(written))
    prefix = next((i for i, byte in enumerate(text) if table[byte] >= 64), len(text))
    assert consumed.value == prefix and written.value == min(size, len(expected))
    assert bytes(dst) == expected[:size] + bytes([0x6a]) * (len(dst) - written.value)


def check_quad(quad):
    alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    cases = 0
    for data in (b"abc", bytes(3), bytes([255, 238, 222])):
        for at, capacity in ((0, 4), (1, 5), (0, 1), (2, 5), (2**64 - 1, 5)):
            initial = b"??????"
            dst = view(initial)
            fits = at + 4 <= capacity
            assert quad(dst, capacity, at, view(alphabet), len(alphabet),
                        int.from_bytes(data, "big")) == fits
            expected = initial[:at] + base64.b64encode(data) + initial[at + 4:] if fits else initial
            assert bytes(dst) == expected
            cases += 1
    return cases


def check(encode, decode, quad):
    cases = refusals = 0
    inputs = [b"", b"f", b"fo", b"foo", b"foob", b"fooba", b"foobar",
              bytes(range(256)), bytes([255, 255, 224, 251, 239, 190]),
              bytes((i * 103 + 17) % 256 for i in range(1027))]
    for last_two in (b"+/", b"-_"):
        alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" + last_two
        table = bytearray([255]) * 256
        for i, letter in enumerate(alphabet):
            table[letter] = i
        for data in inputs:
            full = base64.b64encode(data, altchars=last_two)
            for size in {0, max(0, len(full) - 1), len(full), len(full) + 3}:
                encode_case(encode, data, alphabet, full, size)
                cases += 1
            unpadded = full.rstrip(b"=")
            for text in (full, unpadded, unpadded + b"!suffix", full + b"!suffix"):
                for size in {0, 1, max(0, len(data) - 1), len(data), len(data) + 3}:
                    decode_case(decode, text, table, data, size)
                    cases += 1

        blocks = bytes((i * 73 + 255) % 256 for i in range(36))
        encoded = base64.b64encode(blocks, altchars=last_two)
        for stop in range(32):
            damaged = encoded[:stop] + b"!" + encoded[stop + 1:]
            prefix = blocks[:stop * 6 // 8]
            for size in (0, 1, 11, 12, 13, 23, 24):
                decode_case(decode, damaged, table, prefix, size)
                cases += 1
        for size in (0, 63):
            dst, count = view(b"????"), WORD(91)
            assert not encode(view(b"abc"), 3, dst, 4, view(alphabet), size, C.byref(count))
            assert bytes(dst) == b"????" and count.value == 91
            refusals += 1
        for size in (0, 255):
            dst, consumed, written = view(b"???"), WORD(92), WORD(91)
            assert not decode(view(b"Zm9v"), 4, dst, 3, view(table), size,
                              C.byref(consumed), C.byref(written))
            assert bytes(dst) == b"???" and (consumed.value, written.value) == (92, 91)
            refusals += 1
    return cases + check_quad(quad), refusals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--runtime", type=Path, default=CORE / "runtime")
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        procedures = build(Path(tmp), args.native.resolve(), args.runtime.resolve(), args.cc)
        cases, refusals = check(*procedures)
    print(f"{cases} Base64 cases and {refusals} short-alphabet or table refusals passed")
