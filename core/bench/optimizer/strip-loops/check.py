"""Compare checked Core and C across inclusive limits, partial failure, and shared input bytes."""
import argparse
import ctypes as C
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
WORD = (1 << 64) - 1
U64 = C.c_uint64
P8 = C.POINTER(C.c_uint8)


def expected(a, b, width, first, cap, seed):
    i, total, last = first, seed, 0
    while i <= cap:
        if i + width > len(a):
            break
        last = int.from_bytes(a[i:i + width], "little")
        if i + width > len(b):
            break
        total += last * int.from_bytes(b[i:i + width], "big")
        i += width
    signed = (total & 0xffffffff) - ((total & 0x80000000) << 1)
    return int(i > cap), signed & WORD, i, last


def cases(width):
    rng = random.Random(22019 + width)
    storage = rng.randbytes(40 * width + 8)
    seeds = (0, 0x7fffffff, 0xffffffff, 0x100000001, WORD)
    for offset in (0, 1, 5):
        for first in (0, 1, width + 1):
            for n in (0, 1, 7, 8, 9, 15, 16, 17, 25):
                cap = first + n * width
                extent = cap + width
                for na, nb in ((extent, extent), (extent-1, extent), (extent, extent-1),
                               (width, extent), (extent, width)):
                    for seed in seeds:
                        yield storage, offset, na, nb, first, cap, seed
        # The limit can be the final byte of the last complete field.
        yield storage, offset, 8 * width, 8 * width, 0, 8 * width - 1, WORD
        for first, cap in ((3, 2), (WORD, WORD), (WORD-2, WORD-1), (0, WORD)):
            yield storage, offset, width+1, width+1, first, cap, WORD


def check(width, out, compilers, ccs, lake):
    source = (HERE / "prefix.vive").read_text()
    for order in ("le", "be"):
        layout = "u8" if width == 1 else f"u{width * 8}{order}"
        source = source.replace("u16" + order, layout)
    program = out / f"w{width}.vive"
    program.write_text(source.replace("add i i 2", f"add i i {width}"))
    rows = list(cases(width))
    def data(values):
        return ",".join(map(str, values)) or "-"
    casefile = out / f"w{width}.txt"
    with casefile.open("w") as stream:
        for buf, off, na, nb, first, cap, seed in rows:
            a, b = buf[:na], buf[off:off + nb]
            print(data(a), data(b), first, cap, seed, *expected(a, b, width, first, cap, seed), file=stream)
    subprocess.run([lake, "env", "lean", "--run", HERE / "Reference.lean", program, casefile], cwd=CORE, check=True)
    for arm, compiler in enumerate(compilers):
        cfile = out / f"w{width}-{arm}.c"
        with cfile.open("wb") as stream:
            subprocess.run([compiler, "export", program, "observe", "vive_observe"], check=True, stdout=stream)
        for cc in ccs:
            lib = out / f"w{width}-{arm}-{Path(cc).name}.so"
            subprocess.run([cc, "-O2", "-std=c11", "-fPIC", "-shared", "-I", CORE / "runtime", cfile, "-o", lib], check=True)
            call = C.CDLL(str(lib)).vive_observe
            call.restype = C.c_bool
            call.argtypes = [P8, C.c_size_t, P8, C.c_size_t, U64, U64, U64] + [C.POINTER(U64)] * 4
            for buf, off, na, nb, first, cap, seed in rows:
                storage = (C.c_uint8 * len(buf)).from_buffer_copy(buf)
                right = C.cast(C.byref(storage, off), P8)
                result = [U64(0xdeadbeef) for _ in range(4)]
                assert call(storage, na, right, nb, first, cap, seed, *map(C.byref, result))
                actual = tuple(x.value for x in result)
                assert actual == expected(buf[:na], buf[off:off + nb], width, first, cap, seed)
                assert bytes(storage) == buf
            print(cc, compiler, width, len(rows), "matching overlapping-view calls", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native-c", action="append", type=Path)
    ap.add_argument("--cc", action="append")
    ap.add_argument("--lake", default="lake")
    args = ap.parse_args()
    binaries = [p.resolve() for p in args.native_c or [CORE / ".lake/build/bin/nativeC"]]
    with tempfile.TemporaryDirectory(prefix="vive-strip-loops-") as name:
        for width in (1, 2, 3, 4, 6, 8):
            check(width, Path(name), binaries, args.cc or ["cc"], args.lake)


if __name__ == "__main__":
    main()
