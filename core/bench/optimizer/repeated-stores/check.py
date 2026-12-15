"""Compare countdown and index-bounded stores with the reference machine."""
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
        (0, 0x123456789ABCDEF & limit, limit, min(limit + 1, MAX)),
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


def counted(work, width, order, mode=""):
    suffix = "le" if order == "little" else "be"
    layout = "u8" if width == 1 else f"u{width*8}{suffix}"
    source = work / f"{layout}{'-' + mode if mode else ''}.vive"
    body = (HERE / "fields.vive").read_text().replace("u16le", layout).replace("add index index 2", f"add index index {width}")
    if mode == "changing":
        body = body.replace(f"{layout} value else", f"{layout} count else")
    if mode == "count-first":
        inc = f"add index index {width}"
        body = body.replace(f"{inc}\n  sub count count 1", f"sub count count 1\n  {inc}")
    if mode == "nonzero":
        body = body.replace("eq count 0 -> done repeat", "le 1 count -> repeat done")
    if mode == "modular":
        body = body.replace(f"add index index {width}", f"sub index index {MAX + 1 - width}")
        body = body.replace("sub count count 1", f"add count {MAX} count")
    source.write_text(body)
    return source, list(cases(width, order, mode == "changing"))


def check_reference(fixtures):
    def encode(v):
        return (",".join(map(str, v)) or "-") if isinstance(v, bytes) else str(v)

    args = []
    for source, rows in fixtures:
        record = source.with_suffix(".txt")
        record.write_text("".join(" ".join(map(encode, row)) + "\n" for row in rows))
        args.extend((source, record))
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Reference.lean", *args], cwd=CORE, check=True)


def check_native(source, cc, rows, compiler):
    emitted = source.with_suffix(".c")
    with emitted.open("wb") as out:
        subprocess.run([compiler, "export", source, "fill", "vive_probe"], stdout=out, check=True)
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


def indexed(work, mode):
    source = work / f"indexed-{mode}.vive"
    body = (HERE / "indexed.vive").read_text()
    if mode == "equal":
        body = body.replace("lt index stop -> write done", "eq index stop -> done write")
    if mode == "changing":
        body = body.replace("index value else", "index index else")
    if mode == "stride":
        body = body.replace("add index index 1", "add index index 2")
    if mode == "commuted":
        body = body.replace("add index index 1", "add index 1 index")
    if mode == "reversed":
        body = body.replace("add index index 1", f"sub index {MAX} index")
    if mode == "alternate":
        body = body.replace("loop:\n", "  eq value 254 -> write loop\nloop:\n", 1)
    source.write_text(body)
    rows = []
    for size, first, stop, value in itertools.product(
        (0, 1, 3, 7, 17, 64), (0, 1, 3, 7, MAX), (0, 1, 3, 8, 17, MAX), (0, 113, 254, 255, 256, MAX),
    ):
        before = bytes((17 + 31 * i) & 255 for i in range(size))
        after = bytearray(before)
        cursor = first
        enter = mode == "alternate" and value == 254
        while enter or (cursor != stop if mode == "equal" else cursor < stop):
            enter = False
            byte = cursor if mode == "changing" else value
            if cursor >= size or byte > 255:
                ok = 0
                break
            after[cursor] = byte
            if mode == "reversed":
                cursor = MAX - cursor
            else:
                cursor += 2 if mode == "stride" else 1
        else:
            ok = 1
        rows.append((before, first, stop, value, ok, cursor, stop, bytes(after)))
    return source, rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        counted_cases = [counted(work, width, order) for width in (1, 2, 3, 4, 6, 8)
                         for order in (("little",) if width == 1 else ("little", "big"))]
        counted_cases.extend(counted(work, 2, "little", mode) for mode in ("changing", "modular", "count-first", "nonzero"))
        indexed_cases = [indexed(work, mode) for mode in
                         ("below", "equal", "changing", "stride", "alternate", "commuted", "reversed")]
        check_reference(counted_cases + indexed_cases)
        calls = sum(check_native(source, args.cc, rows, args.compiler) for source, rows in counted_cases)
        indexed_calls = sum(check_native(source, args.cc, rows, args.compiler) for source, rows in indexed_cases)
    print(f"{calls} full native return, cursor, count and memory comparisons matched")
    print(f"{indexed_calls} indexed fill return, cursor, bound and memory comparisons matched")
