"""Compare the Core machine and exported native word operations with unbounded Python integers."""
import argparse
import ctypes as C
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
PROGRAM = HERE / "words.vive"
MASK = (1 << 32) - 1
WORD = (1 << 64) - 1
NAMES = ("rolling", "fields", "counts", "upper", "wide_paths", "bits32", "bits64", "mixed32",
         "accumulate", "observe_high", "union_masks", "peak_quotient", "tag_bits", "limit_masks", "window_peaks",
         "range_masks", "guarded_masks", "mask_peak")

PRODUCTS = ("signed_product","product_bypass","product_call","product_literal")


def result(name, data, seed, mode):
    if name == "mask_peak":
        key = 0x3f800000 | (mode & 0x7fffff)
        peak = seed & MASK
        for i in range(0, len(data) - 3, 4):
            bits = int.from_bytes(data[i:i + 4], "little")
            peak = max(peak, bits ^ key)
        return peak + 1
    if name == "window_peaks":
        width, start = len(data) // 2, mode % 4
        if start + 2 * width > len(data):
            return None
        for row in (start, start + width):
            cells = (int.from_bytes(data[j:j + 4], "little") for j in range(row, row + width - 3, 4))
            seed ^= max(cells, default=0) + 1
        return seed
    state = seed & MASK
    if name in ("limit_masks", "range_masks", "guarded_masks"):
        values = (int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data) - 3, 4))
        if name == "range_masks":
            mags = (v & 0x7fffffff for v in values)
            return int(bool(seed) and any(1 <= m < seed or mode < m < 0x7f800000 for m in mags))
        if name == "guarded_masks":
            if not any(1 <= v < seed for v in values):
                return 0
            return int(data[mode] != 0) if mode < len(data) else None
        return int(any(((v & 0x7fffffff) < (seed | mode) and mode < v) or
                       (v == MASK and v < seed) for v in values))
    if name == "tag_bits":
        return (1 ^ (state >> 31)) ^ (mode >> 31)
    if name == "peak_quotient":
        cells = (int.from_bytes(data[i:i+4], "little") for i in range(0, len(data)-3, 4))
        return (seed // mode) ^ max(cells, default=0) if mode else None
    if name == "union_masks":
        if len(data) % 4:
            return None
        for i in range(0, len(data), 4):
            state |= int.from_bytes(data[i:i+4], "little")
        signed = state if state < 1 << 31 else state - (1 << 32)
        return (signed >> (mode % 32)) & WORD
    if name == "accumulate":
        if len(data) % 2:
            return None
        for i in range(0, len(data), 2):
            value = int.from_bytes(data[i:i+2], "little")
            state = (state + value if mode == 0 else state * value) & MASK
        signed = state if state < 1 << 31 else state - (1 << 32)
        return (signed >> (mode % 32)) & WORD
    if name == "observe_high":
        value = (seed + len(data)) & WORD
        return value & 65535 if mode == 0 else value
    if name == "rolling":
        if mode > len(data):
            return None
        for b in data[:mode]:
            state ^= b
            state = (state ^ 0xedb88320 if state & 1 else state >> 1) >> 8
        return state
    if name == "fields":
        width, order = (2, "little") if mode == 0 else (3, "big") if mode == 1 else (4, "little")
        if len(data) <= width:
            return state >> 31
        return int.from_bytes(data[1:width + 1], order) >> 7
    if name == "counts":
        shift = (0, 31, 32, 63, 64, 95, 96)[mode] if mode < 7 else WORD
        return state >> (shift % 64)
    if name == "upper":
        return seed >> 39
    if name == "bits32":
        return seed >> 7 if seed <= MASK else None
    if name == "bits64":
        return seed >> 7
    if name == "mixed32":
        return (state ^ mode ^ (1 << 31)) >> 9 if mode <= MASK else None
    if mode == 0:
        return (state ^ (1 << 40)) >> 8
    if mode == 1:
        return (int.from_bytes(data[1:9], "big") if len(data) >= 9 else state) >> 8
    return seed >> (mode % 64)


def cases():
    rng = random.Random(260526)
    modes = (0, 1, 2, 3, 4, 5, 6, 7, 31, 32, 63, 64, 95, 96, WORD)
    seeds = (0, 1, 1 << 31, MASK, 1 << 32, (1 << 32) + 1, 1 << 63, WORD, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345,
             0x7ff8000000012345, 0xfff0000000000000)
    for seed, mode in ((MASK, MASK - 1), (MASK, MASK), (MASK + 1, MASK), (MASK, MASK + 1)):
        data = MASK.to_bytes(4, "little")
        yield "limit_masks", data, seed, mode, result("limit_masks", data, seed, mode)
    for mag in (0, 1, 2, 0x7f7fffff, 0x7f800000):
        data = mag.to_bytes(4, "little")
        yield "range_masks", data, 2, 2, result("range_masks", data, 2, 2)
    for sample in range(24):
        data = rng.randbytes(sample)
        for seed in (*seeds, rng.getrandbits(64)):
            for mode in modes:
                for name in NAMES:
                    yield name, data, seed, mode, result(name, data, seed, mode)


def product_cases():
    def signed(x, width):
        sign = 1 << (width-1)
        return ((x & (2*sign-1)) ^ sign) - sign
    halves = (0, 1, 0x7f, 0x80, 0x7fff, 0x8000, 0xffff)
    seeds = (0, 1, 15, 16, 64, 0x100000001, 0x8000_0000_0000_8000, WORD)
    for x in halves:
        for y in halves:
            data = b"x" + x.to_bytes(2,"little") + y.to_bytes(2,"big")
            for seed in seeds:
                for mode in (0, 1, 15, 16, WORD):
                    width = 16 if mode % 2 == 0 else 8
                    a = signed(x,width) >> (seed % width)
                    b = signed(y,16) >> (mode % 16)
                    outputs = (a*b, (signed(x,16) if mode == 0 else seed)*signed(y,16),
                               (0x100000001 if mode == 0 else 0x8000_0000_0000_0001)*signed(mode,16),
                               -signed(seed,16))
                    for name,value in zip(PRODUCTS,outputs):
                        yield name,data,seed,mode,value & WORD
    for n in range(5):
        for name in PRODUCTS[:2]:
            yield name,bytes(n),WORD,0,None


def long_predicates(out, compiler, cc):
    # Check the optimized translation with the C compiler's stock parser depth.
    program, source = out / "long.vive", out / "long.c"
    for mixed in (False, True):
        predicate = "v < 19000"
        for i in reversed(range(511)):
            compare, op = (">=", "&&") if mixed and i % 2 else ("<", "||")
            predicate = f"v {compare} {100 + 37*i} {op} ({predicate})"
        program.write_text(f"""pub fn scan(data:bytes, enabled:word) -> out:word
  found := 0
  for i, v in data.u32le
    if enabled != 0
      mask := {predicate}
      found |= mask & 65535
  return found
""")
        with source.open("wb") as file:
            subprocess.run([compiler, "export", program, "scan", "vive_scan"], stdout=file, check=True)
        subprocess.run([cc, "-std=c11", "-O3", "-fsyntax-only", "-I", CORE / "runtime", source], check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"))
    ap.add_argument("--lake", default="lake")
    args = ap.parse_args()
    rows = [*cases(), *product_cases()]
    with tempfile.TemporaryDirectory(prefix="vive-word-shifts-") as temp:
        out = Path(temp)
        long_predicates(out, args.native_c.resolve(), args.cc)
        casefile = out / "cases.txt"
        with casefile.open("w") as stream:
            for name, data, seed, mode, expected in rows:
                raw = ",".join(map(str, data)) or "-"
                print(name, raw, seed, mode, "-" if expected is None else expected, file=stream)
        subprocess.run([args.lake, "exe", "wordNarrowReference", PROGRAM, casefile],
                       cwd=CORE, check=True)
        sources = []
        for name in NAMES + PRODUCTS:
            path = out / f"{name}.c"
            with path.open("wb") as stream:
                subprocess.run([args.native_c.resolve(), "export", PROGRAM, name, "vive_" + name],
                               stdout=stream, check=True)
            sources.append(path)
        libfile = out / "words.so"
        subprocess.run([args.cc, "-std=c11", "-O3", "-shared", "-fPIC", "-I", CORE/"runtime",
                        *sources, "-o", libfile], check=True)
        lib = C.CDLL(str(libfile))
        funcs = {name: getattr(lib, "vive_" + name) for name in NAMES + PRODUCTS}
        for f in funcs.values():
            f.restype = C.c_bool
            f.argtypes = [C.c_void_p, C.c_size_t, C.c_uint64, C.c_uint64, C.POINTER(C.c_uint64)]
        for name, data, seed, mode, expected in rows:
            source = C.create_string_buffer(data)
            sentinel = 0xcae0_1b1e_1120_d15c
            dst = C.c_uint64(sentinel)
            ok = funcs[name](source, len(data), seed, mode, C.byref(dst))
            observed = ok, dst.value, source.raw[:len(data)]
            target = expected is not None, sentinel if expected is None else expected, data
            if target != observed:
                raise ValueError((name, data.hex(), seed, mode, target, observed))
    print(f"{args.cc} matched {len(rows)} complete native outcomes and input views")


if __name__ == "__main__":
    main()
