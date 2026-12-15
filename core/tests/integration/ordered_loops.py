"""Compare checked loop prefixes, overlap, last values and refusals with scalar execution."""
import argparse
import ctypes as ct
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


CORE = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("ordered_loops") / "transfers.vive"
U64 = ct.c_uint64
MASK = (1 << 64) - 1

sys.path.insert(0, str(CORE.parent))
from core.tests.integration.native_workers import load_workers
from core.tests.integration.reference_cases import Frame, check_native, check_reference


def copy_frames(name, step, width=1, domain=None, cells=False):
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
                    if cells:
                        a, b = a * width, b * width
                    if a + width > size or b + width > size:
                        ok = False
                        break
                    element = expected[a:a + width]
                    last = int.from_bytes(element, "little")
                    if domain is not None and last not in domain:
                        ok = False
                        break
                    expected[b:b + width] = element
                yield Frame(name, (), before, (src, dst, n), ok, bytes(expected), last if ok and not cells else None)


def scatter_frames():
    cases = [(0, 0, MASK), (1, 5, 0), (1, 6, 3), (0, 6, 4),
             (0, 10, 1), (0, 4, MASK), (1 << 63, (1 << 63) + 4, 4)]
    for first, stop, pitch in cases:
        before = bytes(range(17))
        data = bytearray(before)
        ok = True
        for i in range(first, stop):
            src, dst = (i - first) * 2, (i * pitch) & MASK
            if max(src, dst) + 2 > len(data):
                ok = False
                break
            data[dst:dst+2] = data[src:src+2]
        last = (stop - 1) * pitch >> 64 if first < stop else 0
        yield Frame("scatter", (), before, (first, stop, pitch), ok, bytes(data), last if ok else None)


def decimal_frames():
    cases = [(b"", MASK, 0, 0), (b"abc", 2, 2, None), (b"abc", MASK, 2, None)]
    for value in (12345, MASK, MASK + 1, 10**20):
        for zeros in (0, 31):
            digits = bytes(zeros) + bytes(map(int, str(value)))
            cases.append((b"_" + digits, 1, len(digits), value if value <= MASK else None))
    for src, start, count, expected in cases:
        yield Frame("decimal_window", (), src, (start, count), expected is not None, src, expected)


def mark_frames(checked=False):
    wrapped = 1 << 62
    cases = [(0, 0, 0), (3, 0, 1), (16, 1, 4), (27, 0, 7), (64, 2, 16),
             (144, 1, 36), (143, 1, 36), (12, wrapped, wrapped + 4)]
    for size, start, stop in cases:
        before = bytes(range(size))
        expected = bytearray(before)
        last = 31 if checked else 0
        ok = True
        for i in range(start, stop):
            last = i * 4 if checked else i * 4 & MASK
            if last + 4 > size:
                ok = False
                break
            expected[last:last + 4] = b"\xa5" * 4
        name = "mark_checked" if checked else "mark_records"
        yield Frame(name, (), before, (start, stop), ok, bytes(expected), last if ok else None)


def fill_frames():
    before = bytes(range(16))
    for start in (0, 2, 15, 16, MASK):
        for stop in (0, 1, 9, 16, 18, MASK):
            for value in (0, 127, 255, 256):
                expected = bytearray(before)
                at = start
                while at < stop and at < len(expected) and value < 256:
                    expected[at] = value
                    at += 1
                yield Frame("fill", (), before, (start, stop, value), at >= stop, bytes(expected))


def append_frames():
    src = bytes([3, 251, 17, 0, 129, 8, 64, 255])
    initial = bytes([0xcd] * 12)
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
        yield Frame("append_window", (src,), initial, (start, stop, capacity), True, bytes(expected), answer)

    out = bytes([111]) * 32
    cases = [(0, 0), (0, 1), (12, 4), (12, 25), (16, 32), (3, MASK)]
    for first, stop in cases:
        # A refused put leaves all earlier pushes visible.
        expected = bytes(7 if i < first else 239 if i < stop else 111 for i in range(len(out)))
        yield Frame("append_runs", (), out, (first, stop), True, expected, int(stop <= len(out)))


def counted_frames(post):
    name = "posttested" if post else "pretested"
    data = bytes(range(1, 18))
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
                yield Frame(name, (), data[:length], (start, stop), ok, data[:length], value if ok else None)


def xor_frames():
    payload = bytes(range(70))
    seed = 0x123456789abcdef0
    for length in (0, 3, 13, 65):
        for start, stop in ((1, 1), (0, 16), (3, 17), (MASK - 2, MASK)):
            for stride in (0, 1, 4, 7, MASK):
                expected = seed
                for index in range(start, stop):
                    offset = index * stride
                    if offset + 4 > length:
                        break
                    expected ^= int.from_bytes(payload[offset:offset + 4], "little")
                yield Frame("strided_xor", (), payload[:length], (start, stop, stride, seed),
                            True, payload[:length], expected)


def float_frames():
    original = bytearray(24)
    struct.pack_into("<f", original, 0, 1.0)
    struct.pack_into("<f", original, 8, -0.5)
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
                yield Frame("strided_f32", (), bytes(original[:length]), (start, stop, shift, 0x3F800000),
                            cursor >= stop, bytes(expected[:length]))


def check_frames(image, work, lake):
    shifted = [*copy_frames("copy_forward", 1), *copy_frames("copy_checked", 1), *copy_frames("copy_backward", -1),
               *copy_frames("copy_cells", 1, width=4, cells=True),
               *copy_frames("copy_rgb", 1, width=3, cells=True),
               *copy_frames("copy_words", 4, width=4), *copy_frames("copy_range", 1, domain=range(1, 41)),
               *mark_frames(), *mark_frames(checked=True), *fill_frames()]
    aligned = [*decimal_frames(), *scatter_frames(), *counted_frames(False), *counted_frames(True),
               *xor_frames(), *float_frames(), *append_frames()]
    check_native(image, "vive_test_", shifted, left=b"\xae", right=b"\xfa", sentinel=MASK)
    check_native(image, "vive_test_", aligned, right=b"\xfa" * 72)
    check_reference(SOURCE, shifted + aligned, work / "ordered.frames", CORE, lake)
    return len(shifted) + len(aligned)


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

    repeat = image.vive_test_repeat_slice
    repeat.argtypes, repeat.restype = copy.argtypes, copy.restype
    rows = [(b"", 0, b"", 1), (b"x", 2, b"x", 1), (b"x", 4, b"xxx", 1),
            (b"x", MASK, b"xxxxx", 0),
            (b"ab", 4, b"abab", 1), (b"ab", 6, b"abab", 0)]
    for row, stop, appended, ok in rows:
        out = ct.create_string_buffer(b"______", 6)
        complete = U64()
        assert repeat(out, 6, row, len(row), stop, ct.byref(complete))
        assert (out.raw, complete.value) == ((b"\x07" + appended).ljust(6, b"_"), ok)
    return len(cases) + len(rows)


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


def check_deep_mapper(binary, source):
    # A long lap can admit a helper whose branches have thousands of pending joins.
    depth = 32_768
    tests = "".join(f"  lt x {depth + 5 - j} else skip{j}\n" for j in range(depth))
    joins = "".join(f"  add x x 11\nskip{j}:\n" for j in reversed(range(depth)))
    work = "  xor x x n\n" * (depth // 2)
    source.write_text(f"""pub proc fold in data:bytes n:word result?:word ok = result err =
  locals x:word sum:word i:word
  set i 0
  set sum 0
next:
  lt i n else done
  bytes.read x data i u16le ?
  call worker x ?
{work}  add sum sum x
  add i i 2
  jump next
done:
  set result sum
  return ok
end
proc worker in x:word ok = err =
{tests}{joins}  return ok
end
""")
    subprocess.run([binary / "nativeC", "export-local", source, "--public-prefix", "vive_"],
                   stdout=subprocess.DEVNULL, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=CORE / ".lake/build/bin")
    parser.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-ordered-") as tmp:
        check_deep_mapper(args.bin_dir, Path(tmp) / "fold.vive")
        image = load_workers(CORE, os.environ.get("CC", "cc"), tmp, SOURCE, prefix="vive_test_",
                             flags=("-std=c11", "-O3"), bin_dir=args.bin_dir)
        cases = check_frames(image, Path(tmp), args.lake)
        cases += check_shared_spans(image) + check_record_low(image) + check_append_slice(image)
        cases += check_signed_zip(image) + check_sample_runs(image)
        print(f"{cases} ordered copy, fill, counted, strided FP and call frames matched.")
