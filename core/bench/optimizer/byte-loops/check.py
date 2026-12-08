"""Compare compiled byte loops and the Core machine on identical inputs."""
import argparse
import ctypes as ct
import mmap
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WORD = (1 << 64) - 1
RANGE_CASES = ("fill_range", "sum_range", "chase_range")
FIELDS = {"fill_u16be": (2, "big"), "fill_u24le": (3, "little"),
          "fill_u32le": (4, "little"), "fill_u64be": (8, "big"),
          "fill_descending": (4, "little")}
NAMES = (*RANGE_CASES, "fill_pairs", *FIELDS)
WRITERS = {"fill_range", "fill_pairs", *FIELDS}


def expected(name, initial, index, stop, value):
    data = bytearray(initial)
    total, remaining = 0, 3
    while index < stop:
        if index >= len(data):
            return None, bytes(data)
        if name == "fill_range":
            if value > 255:
                return None, bytes(data)
            data[index] = value
        elif name == "sum_range":
            total += data[index]
        else:
            index = data[index]
            if index >= len(data):
                return None, bytes(data)
            total = data[index]
            remaining -= 1
            if remaining == 0:
                break
        index += 1
    return (index if name == "fill_range" else total), bytes(data)


def cases():
    for n in (0, 1, 2, 3, 8, 17):
        offsets = sorted({0, 1, 2, n, n + 1, WORD})
        patterns = {bytes(range(n)), bytes((7 * i + 1) % 256 for i in range(n)), bytes([255]) * n}
        for data in sorted(patterns):
            for start in offsets:
                for stop in offsets:
                    for name in RANGE_CASES:
                        for value in ((0, 255, 256, WORD) if name == "fill_range" else (0,)):
                            result, after = expected(name, data, start, stop, value)
                            yield name, data, start, stop, value, result, after

    for name, (width, order) in FIELDS.items():
        limit = (1 << (8 * width)) - 1
        for length in (0, 7, 127, 128, 131, 136, 255, 256, 263, 511, 1032):
            cells = length // width
            for start, stop in ((0, cells), (1, cells), (1, cells + 1), (WORD, WORD)):
                for value in (0, limit, 0x123456789abcdef0 & limit, (limit + 1) & WORD):
                    initial = b"x" * length
                    after = bytearray(initial)
                    result = max(start, stop)
                    for j in range(start, stop):
                        i = stop - 1 - (j - start) if name == "fill_descending" else j
                        if i >= cells or value > limit:
                            result = None
                            break
                        after[i*width:(i+1)*width] = value.to_bytes(width, order)
                    yield name, initial, start, stop, value, result, bytes(after)

    yield "fill_pairs", b"xxxxxx", 1, 3, 9, 3, b"xx\x09\x01\x09\x02"
    yield "fill_pairs", b"xxxxx", 1, 3, 9, None, b"xx\x09\x01\x09"
    yield "fill_pairs", b"xx", 0, 1, 256, None, b"xx"
    yield "fill_pairs", b"", WORD, WORD, 256, WORD, b""
    yield "fill_pairs", b"xx", 1 << 63, (1 << 63) + 1, 7, None, b"\x07x"


def octets(data):
    return ",".join(map(str, data)) or "-"


def reference(core, work, inputs):
    path = work / "cases.txt"
    with path.open("w") as f:
        for name, data, start, stop, value, result, after in inputs:
            print(name, octets(data), start, stop, value, "-" if result is None else result, octets(after), file=f)
    subprocess.run(["lake", "env", "lean", "--run", HERE / "reference.lean", HERE / "loops.vive", path],
                   cwd=core, check=True)


def native(core, compiler, cc, work, inputs):
    units = []
    for name in NAMES:
        unit = work / f"{name}.c"
        with unit.open("w") as f:
            subprocess.run([compiler, "export", HERE / "loops.vive", name, "vive_" + name], stdout=f, check=True)
        units.append(unit)
    library = work / "loops.so"
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-shared", "-I", core / "runtime", *units, "-o", library], check=True)
    image = ct.CDLL(str(library))
    functions = {}
    for name in NAMES:
        fn = getattr(image, "vive_" + name)
        fn.argtypes = [ct.c_void_p, ct.c_size_t] + [ct.c_uint64] * (3 if name in WRITERS else 2) + [ct.POINTER(ct.c_uint64)]
        fn.restype = ct.c_bool
        functions[name] = fn
    page = mmap.PAGESIZE
    protect = ct.CDLL(None, use_errno=True).mprotect
    protect.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int]
    with mmap.mmap(-1, 3 * page) as region:
        base = ct.addressof(ct.c_char.from_buffer(region))
        for guard in (base, base + 2 * page):
            if protect(guard, page, 0):
                raise OSError(ct.get_errno(), "mprotect")
        for name, data, start, stop, value, result, after in inputs:
            for ptr in (base + page, base + 2 * page - len(data)):
                ct.memmove(ptr, data, len(data))
                output = ct.c_uint64(4567)
                args = [ptr, len(data), start, stop] + ([value] if name in WRITERS else [])
                ok = functions[name](*args, ct.byref(output))
                observed = ok, output.value, ct.string_at(ptr, len(data))
                wanted = result is not None, 4567 if result is None else result, after
                if observed != wanted:
                    raise ValueError((name, data, start, stop, value, observed, wanted))
    print(f"{cc} matched {2 * len(inputs)} guarded calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--native-only", action="store_true")
    args = parser.parse_args()
    core = args.core.resolve()
    inputs = list(cases())
    with tempfile.TemporaryDirectory(prefix="vive-byte-loops-") as temp:
        work = Path(temp)
        if not args.native_only:
            reference(core, work, inputs)
        native(core, args.compiler or core / ".lake/build/bin/nativeC", args.cc, work, inputs)
