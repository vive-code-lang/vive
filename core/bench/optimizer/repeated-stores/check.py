"""Compare counted stores with the reference machine, including both exit states."""
import argparse
import ctypes as C
import itertools
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
MAX = (1 << 64) - 1
WORD = C.c_uint64


def cases(width, order, changing):
    limit = (1 << (8 * width)) - 1
    for n, first, count, value in itertools.product(
        (0, width - 1, width, width + 1, 3 * width, 7 * width + 1),
        (0, 1, width, MAX), (0, 1, 2, 5, MAX),
        (0, min(0x123456789ABCDEF, limit), limit, min(limit + 1, MAX)),
    ):
        before = bytes((17 + 31 * i) & 255 for i in range(n))
        after = bytearray(before)
        cursor, left, ok = first, count, 0
        while cursor + width <= n:
            field = left if changing else value
            if field > limit:
                break
            after[cursor:cursor + width] = field.to_bytes(width, order)
            cursor += width
            left = (left - 1) & MAX
            if left == 0:
                ok = 1
                break
        yield before, first, count, value, ok, cursor, left, bytes(after)


def check(work, cc, width, order, changing=False):
    suffix = "le" if order == "little" else "be"
    layout = "u8" if width == 1 else f"u{width*8}{suffix}"
    source = work / f"{layout}{'-changing' if changing else ''}.vive"
    body = (HERE / "fields.vive").read_text().replace("u16le", layout).replace("add index index 2", f"add index index {width}")
    if changing:
        body = body.replace(f"{layout} value else", f"{layout} count else")
    source.write_text(body)
    rows = list(cases(width, order, changing))
    def encode(v):
        return (",".join(map(str, v)) or "-") if isinstance(v, bytes) else str(v)
    record = source.with_suffix(".txt")
    record.write_text("".join(" ".join(map(encode, row)) + "\n" for row in rows))
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Reference.lean", source, record], cwd=CORE, check=True)
    emitted = source.with_suffix(".c")
    with emitted.open("wb") as out:
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export", source, "fill", "vive_probe"], stdout=out, check=True)
    lib = source.with_suffix(".so")
    subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-shared", "-I", CORE / "runtime", emitted, "-o", lib], check=True)
    fun = C.CDLL(str(lib)).vive_probe
    fun.argtypes = [C.c_void_p, C.c_size_t, WORD, WORD, WORD, *([C.POINTER(WORD)] * 3)]
    fun.restype = C.c_bool
    for before, first, count, value, ok, next_, left, after in rows:
        for pad in (0, 3):
            initial = b"\xA5" * pad + before + b"\xB7" * 8
            data = C.create_string_buffer(initial)
            outs = [WORD(MAX) for _ in range(3)]
            assert fun(C.byref(data, pad), len(before), first, count, value, *map(C.byref, outs))
            assert tuple(w.value for w in outs) == (ok, next_, left)
            assert data.raw == initial[:pad] + after + initial[pad+len(before):] + b"\0"
    return len(rows) * 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        calls = sum(check(work, args.cc, width, order) for width in (1, 2, 3, 4, 8)
                    for order in (("little",) if width == 1 else ("little", "big")))
        calls += check(work, args.cc, 2, "little", changing=True)
    print(f"{calls} full native return, cursor, count and memory comparisons matched")
