"""Compare checked loop prefixes, overlap, last values and refusals with scalar execution."""
import argparse
import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import tempfile


CORE = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("ordered_loops") / "transfers.vive"
U64 = ct.c_uint64
MASK = (1 << 64) - 1


def load(work, bin_dir):
    products = []
    for name in ("copy_forward", "copy_backward", "copy_words", "copy_range", "fill", "mark_records", "pretested", "posttested", "strided_xor",
                 "record_low", "strided_f32", "observe_spans", "append_window", "append_runs", "append_slice", "decimal_window", "scatter", "signed_zip", "sample_runs"):
        c = work / (name + ".c")
        with c.open("w") as stream:
            subprocess.run([bin_dir / "nativeC", "export", SOURCE, name, "vive_test_" + name],
                           stdout=stream, check=True)
        products.append(c)
    lib = work / "transfers.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O3", "-shared", "-fPIC",
                    "-I", CORE / "runtime", *products, CORE / "runtime/runtime.c", "-o", lib], check=True)
    return ct.CDLL(str(lib))


def check_copy(image, name, step, width=1, domain=None):
    copy = getattr(image, "vive_test_" + name)
    copy.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, U64, ct.POINTER(U64)]
    copy.restype = ct.c_bool
    count = 0
    size = 72
    before = bytes(range(size))
    for src in (0, 1, 5, 8, 9, 32, size - width, MASK):
        for dst in (0, 2, 5, 7, 10, 32, size - width, MASK):
            for n in (0, 1, 3, 6, 16, 35):
                expected = bytearray(before)
                last = 0
                ok = True
                for i in range(n):
                    a, b = (src + i * step) & MASK, (dst + i * step) & MASK
                    if a + width > size or b + width > size:
                        ok = False
                        break
                    element = expected[a:a + width]
                    last = int.from_bytes(element, "little")
                    if domain is not None and last not in domain:
                        ok = False
                        break
                    expected[b:b + width] = element
                buf = ct.create_string_buffer(b"\xae" + before + b"\xfa")
                out = U64(MASK)
                actual = copy(ct.byref(buf, 1), size, src, dst, n, ct.byref(out))
                assert (actual, out.value, buf.raw[:-1]) == (
                    ok, last if ok else MASK, b"\xae" + expected + b"\xfa"), (name, src, dst, n)
                count += 1
    return count


def check_scatter(image):
    run = image.vive_test_scatter
    run.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, U64, ct.POINTER(U64)]
    run.restype = ct.c_bool
    cases = [(0, 0, MASK), (1, 5, 0), (1, 6, 3), (0, 6, 4),
             (0, 10, 1), (0, 4, MASK), (1 << 63, (1 << 63) + 4, 4)]
    for first, stop, pitch in cases:
        data = bytearray(range(17))
        buf = (ct.c_uint8 * len(data))(*data)
        ok = True
        for i in range(first, stop):
            src, dst = (i - first) * 2, (i * pitch) & MASK
            if max(src, dst) + 2 > len(data):
                ok = False
                break
            data[dst:dst+2] = data[src:src+2]
        high = U64(MASK)
        actual = run(buf, len(buf), first, stop, pitch, ct.byref(high))
        last = (stop - 1) * pitch >> 64 if first < stop else 0
        assert (actual, bytes(buf), high.value) == (ok, data, last if ok else MASK)
    return len(cases)


def check_decimal(image):
    read = image.vive_test_decimal_window
    read.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, ct.POINTER(U64)]
    read.restype = ct.c_bool
    cases = [(b"", MASK, 0, 0), (b"abc", 2, 2, None), (b"abc", MASK, 2, None)]
    for value in (12345, MASK, MASK + 1, 10**20):
        for zeros in (0, 31):
            digits = bytes(zeros) + bytes(map(int, str(value)))
            cases.append((b"_" + digits, 1, len(digits), value if value <= MASK else None))
    for src, start, count, expected in cases:
        result = U64(79)
        ok = read(src, len(src), start, count, ct.byref(result))
        assert (ok, result.value) == (expected is not None, 79 if expected is None else expected)
    return len(cases)


def check_marks(image):
    mark = image.vive_test_mark_records
    mark.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, ct.POINTER(U64)]
    mark.restype = ct.c_bool
    wrapped = 1 << 62
    cases = [(0, 0, 0), (3, 0, 1), (16, 1, 4), (27, 0, 7), (64, 2, 16),
             (144, 1, 36), (143, 1, 36), (12, wrapped, wrapped + 4)]
    for size, start, stop in cases:
        expected = bytearray(range(size))
        buf = ct.create_string_buffer(b"\xae" + bytes(expected) + b"\xfa")
        last = 0
        ok = True
        for i in range(start, stop):
            last = i * 4 & MASK
            if last + 4 > size:
                ok = False
                break
            expected[last:last + 4] = b"\xa5" * 4
        result = U64(MASK)
        assert mark(ct.byref(buf, 1), size, start, stop, ct.byref(result)) == ok
        assert bytes(buf) == b"\xae" + expected + b"\xfa\0"
        assert result.value == (last if ok else MASK)
    return len(cases)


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


def check_append(image, work, lake):
    append = image.vive_test_append_window
    append.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t,
                       U64, U64, U64, ct.POINTER(U64)]
    append.restype = ct.c_bool
    src = bytes([3, 251, 17, 0, 129, 8, 64, 255])
    initial = bytes([0xcd] * 12)
    encoded = lambda b: ",".join(map(str, b)) or "-"
    rows = []
    for start, stop, capacity in ((0, 0, 1), (0, 1, 2), (2, 7, 6), (0, 8, 12),
                                  (2, 7, 3), (0, 9, 12), (7, 9, 2), (MASK, MASK, 1)):
        at, code, copied = start, 0, bytearray([171])
        while at < stop:
            if at >= len(src):
                code = 1
                break
            if len(copied) == capacity:
                code = 2
                break
            copied.append(src[at])
            at += 1
        expected = copied + initial[len(copied):]
        answer = (((at << 8) + len(copied)) * 4 + code) & MASK
        buf, result = ct.create_string_buffer(initial), U64()
        assert append(src, len(src), buf, len(initial), start, stop, capacity, ct.byref(result))
        assert (buf.raw[:-1], result.value) == (expected, answer), (start, stop, capacity)
        rows.append(f"append_window {encoded(src)} {encoded(initial)} {start},{stop},{capacity} "
                    f"1/{answer} {encoded(expected)}")
    records = work / "append-frames.txt"
    records.write_text("\n".join(rows) + "\n")
    subprocess.run([lake, "env", "lean", "--run", SOURCE.parents[1] / "ByteFrames.lean",
                    SOURCE, records], cwd=CORE, check=True)
    return len(rows)


def check_append_fills(image):
    append = image.vive_test_append_runs
    append.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, ct.POINTER(U64)]
    append.restype = ct.c_bool
    cases = [(0, 0), (0, 1), (12, 4), (12, 25), (16, 32), (3, MASK)]
    for first, stop in cases:
        out = (ct.c_uint8 * 32)(*[111] * 32)
        complete = U64(MASK)
        assert append(out, len(out), first, stop, ct.byref(complete))
        # A refused put leaves all earlier pushes visible.
        expected = [7 if i < first else 239 if i < stop else 111 for i in range(len(out))]
        assert (list(out), complete.value) == (expected, int(stop <= len(out)))
    return len(cases)


def check_append_slice(image):
    copy = image.vive_test_append_slice
    copy.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_void_p, ct.c_size_t, U64, ct.POINTER(U64)]
    copy.restype = ct.c_bool
    src = bytes(range(32))
    cases = [(16, 16, 0), (16, 32, 7), (16, 16, 16), (16, 6, 8), (16, 32, MASK)]
    for capacity, length, stop in cases:
        out = ct.create_string_buffer(b"_" * capacity, capacity)
        last = U64()
        assert copy(out, capacity, src, length, stop, ct.byref(last))
        copied = min(capacity, length, stop)
        assert out.raw == src[:copied] + b"_" * (capacity - copied)
        # A failed iteration sets the index before either operation refuses.
        index = 99 if not stop else copied - 1 if copied == stop else copied
        assert last.value == index + (100 if copied == stop else 0)
    return len(cases)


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


def check_strided_xor(image):
    run = image.vive_test_strided_xor
    run.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, U64, U64, ct.POINTER(U64)]
    run.restype = ct.c_bool
    payload = bytes(range(70))
    seed = 0x123456789abcdef0
    count = 0
    for length in (0, 3, 13, 65):
        for start, stop in ((1, 1), (0, 16), (3, 17), (MASK - 2, MASK)):
            for stride in (0, 1, 4, 7, MASK):
                expected = seed
                for index in range(start, stop):
                    offset = index * stride
                    if offset + 4 > length:
                        break
                    expected ^= int.from_bytes(payload[offset:offset + 4], "little")
                out = U64()
                assert run(payload, length, start, stop, stride, seed, ct.byref(out))
                assert out.value == expected, (length, start, stop, stride)
                count += 1
    return count


def check_record_low(image):
    run = image.vive_test_record_low
    run.argtypes = [ct.c_void_p, ct.c_size_t] * 2 + [U64, U64, U64]
    run.restype = ct.c_bool
    src = bytes(range(82))
    cases = [(82, 68, 0, 17), (81, 68, 3, 17), (82, 67, 3, 17), (0, 0, 1, 1)]
    for nsrc, ndst, first, stop in cases:
        dst = ct.create_string_buffer(b"?" * 68, 68)
        expected = bytearray(dst.raw)
        ok = True
        for i in range(first, stop):
            if 5 * i + 2 > nsrc or 4 * (i + 1) > ndst:
                ok = False
                break
            expected[4 * i:4 * (i+1)] = src[5 * i:5 * i + 2] + bytes(2)
        actual = run(dst, ndst, src, nsrc, 4, first, stop)
        assert (actual, dst.raw) == (ok, expected), (nsrc, ndst, first, stop)
    return len(cases)


def check_strided_f32(image):
    run = image.vive_test_strided_f32
    run.argtypes = [ct.c_void_p, ct.c_size_t, U64, U64, U64, U64]
    run.restype = ct.c_bool
    original = bytearray(24)
    struct.pack_into("<f", original, 0, 1.0)
    struct.pack_into("<f", original, 8, -0.5)
    count = 0
    for length in (3, 7, 13, 24):
        for start, stop in ((0, 0), (0, 15), (2, 14), (MASK - 1, MASK)):
            for shift in (0, 1, 3, MASK - 1):
                expected, cursor, acc = original.copy(), start, 1.0
                while cursor < stop:
                    dest = (cursor + shift) & MASK
                    if cursor + 4 > length or dest + 4 > length:
                        break
                    value, = struct.unpack_from("<f", expected, cursor)
                    struct.pack_into("<f", expected, dest, acc + value)
                    acc, = struct.unpack_from("<f", expected, dest)
                    cursor += 3
                actual = ct.create_string_buffer(bytes(original))
                ok = run(actual, length, start, stop, shift, 0x3F800000)
                assert (ok, actual.raw[:-1]) == (cursor >= stop, expected), (length, start, stop, shift)
                count += 1
    return count


def check_shared_spans(image):
    run = image.vive_test_observe_spans
    run.argtypes = [ct.c_void_p, ct.c_size_t] * 3 + [U64] * 6 + [ct.POINTER(U64)]
    run.restype = ct.c_bool
    source = bytes([7, 0, 19, 250, 31, 45, 54, 67])
    # Extents, two cursor intervals, marker/bias, committed byte indices, live word, trace and outcome.
    cases = [
        ((8, 8, 1), (0, 3), (4, 8), MASK, 1, (0, 1, 2, 4, 5, 6, 7), 67, 67, True),
        ((3, 8, 1), (0, 5), (0, 0), MASK, 0, (0, 1, 2), 19, 19, False),
        ((8, 3, 1), (0, 5), (0, 0), MASK, 0, (0, 1, 2), 250, 250, False),
        ((8, 8, 1), (0, 6), (0, 0), 19, 1, (0, 1), 4096 + 19, 19, False),
        ((8, 8, 1), (0, 6), (0, 0), MASK, 6, (0, 1, 2), 250, 250, False),
        ((6, 8, 1), (0, 2), (4, 8), MASK, 1, (0, 1, 4, 5), 45, 45, False),
        ((8, 6, 1), (0, 2), (4, 8), MASK, 1, (0, 1, 4, 5), 54, 54, False),
        ((8, 8, 1), (0, 2), (5, 8), 54, 1, (0, 1, 5), 4096 + 54, 54, False),
        ((8, 8, 0), (0, 3), (4, 8), MASK, 0, (), 7, 0x88, False),
        ((8, 8, 1), (4, 4), (MASK - 1, MASK), MASK, 0, (), 777, 0x88, False),
        ((0, 0, 1), (2, 2), (7, 7), MASK, 0, (), 777, 0x88, True),
        ((8, 8, 1), (0, 8), (0, 0), MASK, MASK - 2, range(8), 67, 67, True),
    ]
    for extents, first, later, marker, bias, prefix, last, traced, ok in cases:
        src = ct.create_string_buffer(b"\xaa" + source + b"\xbb")
        dst = ct.create_string_buffer(b"\xdd" + b"\xcc" * len(source) + b"\xee")
        trace = ct.create_string_buffer(b"\x99\x88\x77")
        expected = bytearray(dst.raw)
        for i in prefix:
            expected[i + 1] = 255 if source[i] == 0 else (source[i] + bias) & MASK
        report = U64(MASK)
        nsrc, ndst, ntrace = extents
        assert run(ct.byref(src, 1), nsrc, ct.byref(dst, 1), ndst, ct.byref(trace, 1), ntrace,
                   *first, *later, marker, bias, ct.byref(report))
        assert (report.value, dst.raw, trace.raw) == (
            2 * last + ok, expected, bytes([0x99, traced, 0x77, 0])
        ), (extents, first, later, marker, bias)
    return len(cases)


def check_sample_runs(image):
    fn = image.vive_test_sample_runs
    fn.argtypes = [ct.c_void_p, ct.c_size_t] * 2 + [U64]
    fn.restype = ct.c_bool
    cases = [
        ([5, 33, 2, 41, -1], 1, True, [17, 14, 11, 41, 38, 35]),
        ([3, 99, 1, 17, -7], 1, True, [15, 13, 5, 39, 37, 29]),
        ([3, 99, 1], 1, False, [15, 13, 0, 0, 0, 0]),
        ([], 1, False, [0] * 6),
        ([], 0, True, [12, 18, 24, 36, 42, 48]),
    ]
    for values, indexed, status, expected in cases:
        offsets = (ct.c_int64 * len(values))(*values)
        dst = (ct.c_uint8 * 6)()
        ok = fn(dst, len(dst), offsets, len(offsets), indexed)
        assert (ok, list(dst)) == (status, expected)
    return len(cases)


def check_signed_zip(image):
    fn = image.vive_test_signed_zip
    pair = [ct.c_void_p, ct.c_size_t]
    fn.argtypes = pair * 3 + [U64]
    fn.restype = ct.c_bool
    values = [-(1 << 63), 17, -1, 0, (1 << 63) - 1, 42, -29, 17]
    a = (ct.c_int64 * len(values))(*values)
    b = (ct.c_int64 * len(values))(*reversed(values))
    result = b"".join(((x - y) & MASK).to_bytes(8, "little") for x, y in zip(a, b))
    # The first short source or output ends publication after the same prefix.
    cases = [(0, 0, 0, 0), (8, 8, 8, 64), (7, 8, 7, 63), (8, 3, 8, 64),
             (8, 8, 4, 64), (8, 8, 8, 39), (MASK, 8, 8, 64)]
    for count, x, y, size in cases:
        prefix = 8 * min(count, x, y, size // 8)
        dst = ct.create_string_buffer(b"\xa5" * 72, 72)
        ok = fn(dst, size, a, x, b, y, count)
        assert (ok, dst.raw) == (count == prefix // 8, result[:prefix] + b"\xa5" * (72 - prefix))
    return len(cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ordered-") as tmp:
        image = load(Path(tmp), args.bin_dir)
        cases = check_copy(image, "copy_forward", 1) + check_copy(image, "copy_backward", -1)
        cases += check_copy(image, "copy_words", 4, width=4)
        cases += check_copy(image, "copy_range", 1, domain=range(1, 41))
        cases += check_decimal(image) + check_scatter(image) + check_signed_zip(image) + check_sample_runs(image)
        cases += check_marks(image) + check_strided_xor(image) + check_record_low(image)
        cases += check_fill(image) + check_counted(image, False) + check_counted(image, True)
        cases += check_strided_f32(image) + check_shared_spans(image)
        cases += check_append(image, Path(tmp), args.lake) + check_append_fills(image) + check_append_slice(image)
        print(f"{cases} ordered copy, fill, counted, strided FP and call frames matched.")
