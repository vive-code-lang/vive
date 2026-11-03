"""Compare checked loop prefixes, overlap, last values and refusals with scalar execution."""
import ctypes as ct
import os
from pathlib import Path
import subprocess
import tempfile


CORE = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("ordered_loops") / "transfers.vive"
U64 = ct.c_uint64
MASK = (1 << 64) - 1


def load(work):
    products = []
    for name in ("copy_forward", "copy_backward", "fill", "pretested", "posttested"):
        c = work / (name + ".c")
        with c.open("w") as stream:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", SOURCE, name, "vive_test_" + name],
                           stdout=stream, check=True)
        products.append(c)
    lib = work / "transfers.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-shared", "-fPIC",
                    "-I", CORE / "runtime", *products, "-o", lib], check=True)
    return ct.CDLL(str(lib))


def check_copy(image, name, step):
    copy = getattr(image, "vive_test_" + name)
    copy.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, U64, ct.POINTER(U64)]
    copy.restype = ct.c_bool
    count = 0
    for src in (0, 1, 5, 8, 9, 15, MASK):
        for dst in (0, 2, 5, 7, 10, 15, MASK):
            for n in (0, 1, 3, 6, 16):
                before = bytes(range(16))
                expected = bytearray(before)
                last = 0
                ok = True
                for i in range(n):
                    a, b = (src + i * step) & MASK, (dst + i * step) & MASK
                    if a >= len(expected) or b >= len(expected):
                        ok = False
                        break
                    last = expected[a]
                    expected[b] = last
                buf = ct.create_string_buffer(b"\xae" + before + b"\xfa")
                out = U64(MASK)
                actual = copy(ct.byref(buf, 1), 16, src, dst, n, ct.byref(out))
                assert (actual, out.value, buf.raw[:-1]) == (
                    ok, last if ok else MASK, b"\xae" + expected + b"\xfa"), (name, src, dst, n)
                count += 1
    return count


def check_fill(image):
    fill = image.vive_test_fill
    fill.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, U64]
    fill.restype = ct.c_bool
    count = 0
    for start in (0, 2, 15, 16, MASK):
        for stop in (0, 1, 9, 16, 18, MASK):
            for value in (0, 127, 255, 256):
                expected = bytearray(range(16))
                at = start
                while at < stop and at < len(expected) and value < 256:
                    expected[at] = value
                    at += 1
                buf = ct.create_string_buffer(b"\xae" + bytes(range(16)) + b"\xfa")
                actual = fill(ct.byref(buf, 1), 16, start, stop, value)
                assert (actual, buf.raw[:-1]) == (
                    at >= stop, b"\xae" + expected + b"\xfa"), (start, stop, value)
                count += 1
    return count


def check_counted(image, post):
    run = image.vive_test_posttested if post else image.vive_test_pretested
    run.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, ct.POINTER(U64)]
    run.restype = ct.c_bool
    data = bytes(range(1, 18))
    count = 0
    for length in (0, 1, 8, len(data)):
        for start in (0, 1, 7, 16, MASK):
            for stop in (0, 1, 8, 14, 18, MASK):
                cursor, value, ok = start, 17, True
                while (post and cursor == start) or cursor < stop:
                    if cursor + 1 >= length:
                        ok = False
                        break
                    value = ((value ^ data[cursor]) * 16777619 & MASK) ^ data[cursor + 1]
                    cursor += 2
                out = U64(MASK)
                actual = run(data, length, start, stop, ct.byref(out))
                assert (actual, out.value) == (ok, value if ok else MASK), (post, length, start, stop)
                count += 1
    return count


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="vive-ordered-") as tmp:
        image = load(Path(tmp))
        cases = check_copy(image, "copy_forward", 1) + check_copy(image, "copy_backward", -1)
        cases += check_fill(image) + check_counted(image, False) + check_counted(image, True)
        print(f"{cases} ordered copy, fill and pre/post-tested frames matched.")
