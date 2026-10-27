"""Exercise both decimal overflow policies through the native API."""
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
    library = tmp / "ascii.so"
    subprocess.run([cc, "-O2", "-std=c11", "-shared", "-fPIC", "-I", CORE / "runtime",
                    tmp / "vive_uint.c", tmp / "vive_exact.c", "-o", library], check=True)
    lib = C.CDLL(str(library))
    for function, outputs in ((lib.vive_uint, 3), (lib.vive_exact, 2)):
        function.argtypes = [C.c_char_p, C.c_size_t, WORD, WORD] + [C.POINTER(WORD)] * outputs
        function.restype = C.c_bool

    for data, start, limit, expected in (
        (b"x99;", 1, 99, (3, 99, 0)),
        (b"x1007;", 1, 99, (5, 99, 1)),
        (b"9;", 1, 99, None),
        (b"18446744073709551616", 0, MAX, (20, MAX, 1)),
    ):
        exact = expected[:2] if expected and not expected[2] else None
        for function, want, count in ((lib.vive_uint, expected, 3), (lib.vive_exact, exact, 2)):
            outputs = [WORD(73) for _ in range(count)]
            ok = function(data, len(data), start, limit, *map(C.byref, outputs))
            assert ok == (want is not None), data
            assert tuple(out.value for out in outputs) == (want or (73,) * count), data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(options.native.resolve(), options.cc, Path(work))
