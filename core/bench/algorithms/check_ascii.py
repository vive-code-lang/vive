"""Exercise integer readers and hex decoding through the native API."""
import argparse
import ctypes as C
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
WORD = C.c_uint64
MAX = 2**64 - 1


def check(native, cc, tmp):
    subprocess.run([native, "export-many", CORE / "std/ascii.vive", tmp,
                    "ascii_uint", "vive_uint", "ascii_uint_exact", "vive_exact"], check=True)
    subprocess.run([native, "export-many", CORE / "std/ascii_unsigned.vive", tmp,
                    "ascii_unsigned", "vive_unsigned", "ascii_unsigned_decimal", "vive_decimal"], check=True)
    subprocess.run([native, "export-many", CORE / "std/ascii_signed.vive", tmp,
                    "ascii_signed", "vive_signed"], check=True)
    subprocess.run([native, "export-many", CORE / "std/hex.vive", tmp,
                    "hex_decode", "vive_hex"], check=True)
    library = tmp / "ascii.so"
    subprocess.run([cc, "-O2", "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime",
                    *sorted(tmp.glob("vive_*.c")), "-o", library], check=True)
    lib = C.CDLL(str(library))
    for function, outputs in ((lib.vive_uint, 3), (lib.vive_exact, 2)):
        function.argtypes = [C.c_char_p, C.c_size_t, WORD, WORD] + [C.POINTER(WORD)] * outputs
        function.restype = C.c_bool

    for data, start, limit, expected in (
        (b"x99;", 1, 99, (3, 99, 0)),
        (b"x1007;", 1, 99, (5, 99, 1)),
        (b"x1" + b"0" * 257 + b"!1", 1, 99, (259, 99, 1)),
        (b"9;", 1, 99, None),
        (b"18446744073709551616", 0, MAX, (20, MAX, 1)),
    ):
        exact = expected[:2] if expected and not expected[2] else None
        for function, want, count in ((lib.vive_uint, expected, 3), (lib.vive_exact, exact, 2)):
            outputs = [WORD(73) for _ in range(count)]
            ok = function(data, len(data), start, limit, *map(C.byref, outputs))
            assert ok == (want is not None), data
            assert tuple(out.value for out in outputs) == (want or (73,) * count), data

    def scan(fn, data, *inputs):
        fn.argtypes = [C.c_char_p, C.c_size_t] + [WORD] * len(inputs) + [C.POINTER(WORD)] * 3
        fn.restype = C.c_bool
        outputs = [WORD(73) for _ in range(3)]
        ok = fn(data, len(data), *inputs, *map(C.byref, outputs))
        result = tuple(out.value for out in outputs)
        assert ok or result == (73, 73, 73)
        return result if ok else None

    for data, start, radix, mask, expected in (
        (b"x\t-0XfF!", 1, 16, 255, (7, 1, 0)),
        (b"-0x10000!", 0, 16, 255, (8, 255, 1)),
        (b"-0X1" + b"0" * 65 + b"G7", 0, 16, 255, (69, 255, 1)),
        (b" +0xg", 0, 16, MAX, (3, 0, 0)),
        (b"x \t-", 1, 16, MAX, (1, 0, 0)),
        (b"0B1012", 0, 2, MAX, (5, 5, 0)),
        (b"aZ\x00b", 0, 36, MAX, (2, 395, 0)),
        (b"ffffffffffffffff", 0, 16, MAX, (16, MAX, 0)),
        (b"10000000000000000", 0, 16, MAX, (17, MAX, 1)),
        (b"8", 0, 0, MAX, None),
        (b"8", 0, 37, MAX, None),
        (b"8", 2, 10, MAX, None),
    ):
        assert scan(lib.vive_unsigned, data, start, radix, mask) == expected, data
    assert scan(lib.vive_decimal, b"-256", 0, 255) == (4, 255, 1)
    assert scan(lib.vive_signed, b"-8000000000000000", 0, 16) == (17, 1 << 63, 0)
    assert scan(lib.vive_signed, b"8000000000000000", 0, 16) == (16, (1 << 63) - 1, 1)

    lib.vive_hex.argtypes = [C.c_char_p, C.c_size_t, C.c_char_p, C.c_size_t, C.POINTER(WORD)]
    lib.vive_hex.restype = C.c_bool
    for text, size, ok, expected in (
        (b"aF5b", 2, True, b"\xaf["),
        (b"aF5g", 2, False, b"\xaf?"),
        (b"aF5", 2, False, b"??"),
        (b"aF5b", 1, False, b"??"),
    ):
        dst, count = C.create_string_buffer(b"??"), WORD(73)
        assert lib.vive_hex(text, len(text), dst, size, C.byref(count)) == ok
        assert (dst.raw, count.value) == (expected + b"\x00", 2 if ok else 73)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(options.native.resolve(), options.cc, Path(work))
