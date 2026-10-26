"""Check byte fields at both ends of a protected page against the Core machine."""
import argparse
import ctypes as ct
import mmap
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "byte-views"))
from packed import LAYOUTS, MAX


def program():
    blocks = ["import storage"]
    for _, _, layout in LAYOUTS:
        blocks.append(f"""proc read_{layout} in src:bytes at:word out?:word ok = out err =
  bytes.read out src at {layout} ?
  return ok
end""")
        blocks.append(f"""proc put_{layout} in dst:mutbytes at:word value:word out?:word ok = out err =
  bytes.write dst at {layout} value ?
  set out value
  return ok
end""")
    blocks.append("""proc mixed in dst:mutbytes at:word value:word out?:word ok = out err =
  bytes.write dst 0 u16be 0xabcd ?
  bytes.write dst at u32le value ?
  bytes.read out dst at u32le ?
  return ok
end""")
    return "\n\n".join(blocks) + "\n"


def cases():
    for size in (0, 1, 2, 3, 4, 7, 8, 9, 13, 17):
        original = bytes((131 + size * 17 + i * 73) % 256 for i in range(size))
        for width, order, layout in LAYOUTS:
            maximum = (1 << (8 * width)) - 1
            offsets = {*range(min(size + 2, 9)), max(0, size - width), size, size + 1, MAX}
            for offset in sorted(offsets):
                fits = offset + width <= size
                word = int.from_bytes(original[offset:offset + width], order) if fits else None
                yield "read_" + layout, original, offset, 0, word, original
                values = {0, 1, 0x123456789abcdef & maximum, maximum, min(maximum + 1, MAX), MAX}
                for value in sorted(values):
                    after = bytearray(original)
                    ok = fits and value <= maximum
                    if ok:
                        after[offset:offset + width] = value.to_bytes(width, order)
                    yield "put_" + layout, original, offset, value, value if ok else None, bytes(after)

        for offset in sorted({0, 1, 2, 3, max(0, size - 4), size, MAX}):
            for value in (0x1020304, 0xffffffff, 0x100000000):
                after = bytearray(original)
                if size >= 2:
                    after[:2] = b"\xab\xcd"
                ok = size >= 2 and offset + 4 <= size and value <= 0xffffffff
                if ok:
                    after[offset:offset + 4] = value.to_bytes(4, "little")
                yield "mixed", original, offset, value, value if ok else None, bytes(after)


def reference(core, source, inputs, work):
    def octets(data):
        return ",".join(map(str, data)) or "-"

    path = work / "cases.txt"
    with path.open("w") as f:
        for name, before, offset, value, result, after in inputs:
            print(name, octets(before), offset, value, "-" if result is None else result, octets(after), file=f)
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Reference.lean", source, path], cwd=core, check=True)


def native(args, source, inputs):
    names = sorted({row[0] for row in inputs})
    units = []
    for name in names:
        unit = args.work / (name + ".c")
        with unit.open("w") as f:
            subprocess.run([args.compiler, "export", source, name, "vive_" + name], stdout=f, check=True)
        units.append(unit)
    library = args.work / "fields.so"
    flags = ["-U__BYTE_ORDER__"] if args.portable else []
    if args.no_swap:
        flags.append("-D__has_builtin(x)=0")
    subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-shared", *flags, "-I", args.core / "runtime",
                    *units, "-o", library], check=True)

    image = ct.CDLL(str(library))
    functions = {}
    for name in names:
        fn = getattr(image, "vive_" + name)
        argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint64]
        if not name.startswith("read_"):
            argtypes.append(ct.c_uint64)
        fn.argtypes = [*argtypes, ct.POINTER(ct.c_uint64)]
        fn.restype = ct.c_bool
        functions[name] = fn

    page = mmap.PAGESIZE
    protect = ct.CDLL(None, use_errno=True).mprotect
    protect.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_int]
    with mmap.mmap(-1, 3 * page) as memory:
        base = ct.addressof(ct.c_char.from_buffer(memory))
        for guard in (base, base + 2 * page):
            if protect(guard, page, 0):
                raise OSError(ct.get_errno(), "mprotect")
        for name, before, offset, value, result, after in inputs:
            for ptr in (base + page, base + 2 * page - len(before)):
                ct.memmove(ptr, before, len(before))
                out = ct.c_uint64(0xdea110cc)
                extra = [] if name.startswith("read_") else [value]
                ok = functions[name](ptr, len(before), offset, *extra, ct.byref(out))
                expected = result if result is not None else 0xdea110cc
                assert (ok, out.value, ct.string_at(ptr, len(before))) == (result is not None, expected, after)
    print(f"{args.cc} matched {2 * len(inputs)} protected calls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, default=HERE.parents[2])
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--compiler", type=Path)
    parser.add_argument("--cc", default="cc")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--portable", action="store_true", help="hide host byte order")
    modes.add_argument("--no-swap", action="store_true", help="hide compiler swap builtins")
    args = parser.parse_args()
    args.work = args.work.resolve()
    args.work.mkdir(parents=True, exist_ok=True)
    source = args.work / "fields.vive"
    source.write_text(program())
    inputs = list(cases())
    if args.compiler:
        native(args, source, inputs)
    else:
        reference(args.core, source, inputs, args.work)
