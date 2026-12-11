"""Check byte and floating-point maps, their tables and observable FP state."""
import ctypes as ct
from itertools import accumulate
import platform
import struct
import sys

from runner import CORE, HERE, Fixture, Frame, run


def sum_rows(bank, output, first, second, start=0):
    after = bytearray(bank)
    for i in range(start, 16):
        dst, a, b = (base + 4*i for base in (output, first, second))
        if max(dst, a, b) + 4 > len(bank):
            return False, bytes(after)
        x, y = (int.from_bytes(after[p:p+4], "little") for p in (a, b))
        after[dst:dst+4] = ((x + y) & 0xffffffff).to_bytes(4, "little")
    return True, bytes(after)


def row_frames():
    values = (0, 1, 2**63 + 1, 2**64 - 1) * 5
    source = struct.pack("<20Q", *values)
    dst = bytes(len(source))
    for mode in (3, 2**63 + 5):
        mask = 255 if mode == 3 else mode
        result = struct.pack("<20Q", *(v ^ mask for v in values))
        yield Frame("selected_word", (source, b""), dst, (mode, 20), True, result)
    yield Frame("selected_word", (source, source[:31]), dst, (5, 20), False, source[:24] + dst[24:])

    dst = bytes(range(97))
    for key in (3, 23):
        yield Frame("selected_default", (b"",), dst, (key,), True, bytes(v ^ key for v in dst))
    src = bytes([200]) * 33
    yield Frame("selected_default", (src,), dst, (2**63 + 3,), False, src + dst[len(src):])

    source = struct.pack("<4I", 0x40000000, 0x80000000, 0x7fa05000, 0xffc00001) * 9
    squared = struct.pack("<4I", 0x40800000, 0, 0x7fc00000, 0x7fc00000) * 9
    dst = bytes(len(source))
    yield Frame("selected_square", (source,), dst, (36,), True, squared)
    yield Frame("selected_square", (b"",), source, (36,), True, squared)
    yield Frame("selected_square", (source[:71],), dst, (36,), False, squared[:68] + dst[68:])

    cases = [
        (0, 1, 72, 0, 144), (1, 1, 3, 0, 67), (1, 0, 2, 0, 66),
        (0, 1, 3, 0, 67), (0, 1, 72, 3, 113), (1, 0, 72, 0, 115),
        (0, 1, 72, 1, 136), (0, 1, 72, 16, 0),
        (1, 0, 68, 0, 135), (1, 1, 68, 0, 132),
    ]
    for dest, source, pitch, start, n in cases:
        bank = bytes((13 * i + 23) % 256 for i in range(n))
        ok, after = sum_rows(bank, dest*pitch, dest*pitch, source*pitch, start)
        yield Frame("add_rows", (), bank, (dest, source, pitch, start), ok, after)
        if pitch == 68:
            tags = all(j * pitch + 64 < n and bank[j * pitch + 64] for j in (dest, source))
            yield Frame("tagged_rows", (), bank, (dest, source), tags, after if tags else bank)

    for dest, left, right, n in [(0, 1, 2, 201), (1, 0, 1, 135), (2, 1, 1, 201),
                                 (1, 1, 1, 135), (0, 1, 2, 200)]:
        bank = bytes(13 * i % 251 + 1 for i in range(n))
        bases = [68 * i for i in (dest, left, right)]
        ok, after = sum_rows(bank, *bases) if max(bases) + 64 < n else (False, bank)
        yield Frame("tagged_sum", (), bank, (dest, left, right), ok, after)

    # Both tags are in bounds. The offset can overlap the output or read past its view.
    bank = bytes(range(136))
    for offset in (65, 69, 87):
        ok, after = sum_rows(bank, 68, 0, offset)
        yield Frame("offset_sum", (), bank, (1, 0, offset), ok, after)

    bank = struct.pack("<I", 1) * 18
    shifted = pow(17, -1, 2**62)  # 68 * shifted wraps to 4.
    yield Frame("wrapped_rows", (), bank, (shifted, 0), True, struct.pack("<18I", *range(1, 18), 1))
    yield Frame("last_row", (), bank, ((2**64 - 1) // 68, 0), False, bank)

    bank = bytes(47 * i % 256 for i in range(93))
    for first, second in [(1, 47), (47, 2)]:
        after = bytearray(bank)
        for i in range(0, 46, 2):
            a, b = first + i, second + i
            after[a:a+2] = max(after[a:a+2], after[b:b+2])
        yield Frame("brighten", (), bank, (first, second), True, bytes(after))

    for first, count in ((0, 14), (0, 15), (13, 15), (17, 15)):
        after = bytes(i << 4 if first <= i < 16 else 0 for i in range(17))
        ok = count == 14 or first > 16
        yield Frame("tint_through", (bytes(17),), bytes(17), (first, count), ok, after)
    yield Frame("tint_through", (bytes(15),), bytes(17), (0, 15), False,
                bytes(i << 4 for i in range(15)) + bytes(2))


def channel_frames():
    lanes = [(0x80000000, 0, 0), (0x40000000, 0x3f800000, 129), (0x3f000000, 0x3f800000, 127)] * 16
    lanes[17] = (0x7f800001, 0, 255)
    lanes[34] = (0, 0xff7fffff, 255)
    a, b, exponents = zip(*lanes)
    reads = tuple(struct.pack(f"<{len(lanes)}I", *xs) for xs in (a, b))
    expected = struct.pack(f"<{len(lanes)}f", *exponents)
    yield Frame("pair_exponents", reads, bytes(len(expected)), (len(lanes),), True, expected)

    for n in (0, 1, 17, 32, 33):
        values = list(range(1, n + 1))
        yield Frame("previous_cell", (bytes(values),), bytes(n), (n,), True, bytes(range(n)), n)
        src = struct.pack(f"<{n + 1}f", *range(n + 1))
        out = struct.pack(f"<{n}f", *(2.5*i + 0.5 for i in range(n)))
        yield Frame("paired_taps", (src,), bytes(n * 4), (n,), True, out)
        if n:
            yield Frame("paired_taps", (src[:-1],), bytes(n * 4), (n,), False, out[:-4] + bytes(4))

    for n in (17, 32, 33):
        src = b"!" + b"".join(struct.pack("<f", i) + struct.pack(">f", n - i) for i in range(n))
        out = struct.pack(f"<{n}f", *(2*i - n for i in range(n)))
        yield Frame("channel_difference", (src,), bytes(n * 4), (n,), True, out)
        yield Frame("channel_difference", (src[:-1],), bytes(n * 4), (n,), False, out[:-4] + bytes(4))

    src = b"".join(struct.pack("<8d", i, 3, 5, i + 1, 7, 11, 13, i + 2) for i in range(19))
    out = struct.pack("<19d", *(-98 - 5*i for i in range(19)))
    yield Frame("channel_dot_difference", (src,), bytes(len(out)), (19,), True, out)
    yield Frame("channel_dot_difference", (src[:-1],), bytes(len(out)), (19,), False, out[:-8] + bytes(8))

    yield Frame("finite_words", (b"\xff" * 64,), bytes(17), (17,), False, b"\x01" * 16 + b"\x00")


def cell_frames():
    # An extent can anchor a row. Subtracting the extent and cursor
    # together must retain both terms, even for a descending prefix.
    src = bytes(range(48))
    yield Frame("copy_after_extent", (src,), bytes(96), (48,), True, bytes(48) + src)
    yield Frame("copy_after_extent", (src,), bytes(95), (48,), False, bytes(48) + src[:-1])
    yield Frame("copy_before_extent", (src,), bytes(128), (48,), True,
                bytes(32) + src[::-1] + bytes(48))

    # The byte offset can wrap. The complete-cell offset must still fit.
    src, dst = bytes(range(32)), b"!" * 32
    for row, first, n, moved in [(1, 1, 6, 6), (1, 1, 7, 6), (0, 3, 6, 5),
                                 (1 << 61, 0, 8, 8), (0, 1 << 62, 8, 0), (0, 1 << 62, 0, 0)]:
        out = bytearray(dst)
        at = 8 * row % (1 << 64)
        out[4 * first:4 * (first + moved)] = src[at:at + 4 * moved]
        yield Frame("copy_cells", (src,), dst, (row, first, n), moved == n, bytes(out))

    cells = struct.pack("<4I", 6, 8, 10, 0)
    marked = struct.pack("<4I", 6, 9, 11, 0)
    for stop in (4, 5):
        yield Frame("mark_cells", (), cells, (1, stop), True, marked, 8 * 17 + 10)
    yield Frame("mark_cells", (), cells[:-1], (1, 4), False, marked[:-1])
    yield Frame("mark_cells", (), cells, (1 << 62, (1 << 62) + 1), False, cells)

    # A scalar read can refuse between rows after full groups have committed.
    keys = struct.pack("<III", 0, 0x80000000, 31)
    for width, size in ((3, 12), (16, 12), (16, 11), (17, 12), (47, 12)):
        dst = (struct.pack("<IIII", 0, 31, 0x1000001, 0xffffffff) * width)[:12*width]
        data = bytearray(dst)
        for i in range((size//4)*width):
            key = struct.unpack_from("<I", keys, 4*(i//width))[0]
            raw = struct.unpack_from("<I", dst, 4*i)[0]
            bits = struct.unpack("<I", struct.pack("<f", raw))[0]
            struct.pack_into("<I", data, 4*i, bits ^ key)
        yield Frame("converted_rows", (keys[:size],), dst, (3, width, 4*width), size == 12, bytes(data))

    for first, count in ((0, 0), (0, 32), (0, 33), (1 << 62, 32), (1 << 62, 33)):
        src = struct.pack("<f", 1.5) * count
        dst = struct.pack("<f", 2.0) * count
        after = struct.pack("<f", 3.5) * count
        high = (first >> 62) if count else (1 << 64) - 1
        yield Frame("indexed_sum", (src,), dst, (first, first + count), True, after, high)
        if count == 33:
            yield Frame("indexed_sum", (src[:-1],), dst, (first, first + count), False, after[:-4] + dst[-4:])

    values = [0xF003, 0xC0A7, 0xB112] * 11
    packed = struct.pack(">33H", *values)
    for size, count in ((66, 0), (1, 33), (2, 1), (35, 33), (66, 33)):
        terms = values[:min(count, size // 2)]
        for seed in (0x11223344556680F3, 0x8001):
            common = seen = seed
            for value in terms:
                common &= value
                seen |= value
            low, high = min([seed, *terms]), max([seed, *terms])
            yield Frame("collect_bits", (packed[:size],), bytes(40), (count, seed), True,
                        struct.pack("<5Q", common, seen, sum(terms), low, high))
    flags = bytes.fromhex("01 00 02 03 04 05 06 ff 09 00 00 00 00 00 00 01")
    yield Frame("pack_octets", (flags + b"\xff",), b"!!", (0,), True, b"\xa9\x81")
    yield Frame("pack_octets", (flags,), b"!!", (4,), True, b"\xa0\x80")
    yield Frame("pack_octets", (flags[:-1],), b"!!", (1,), False, b"\xa8!")
    yield Frame("intersect_flags", (bytes([1]) * 32,), b"!" * 8, (), True, bytes(8))

    src = bytes(range(256)) + b"!"
    mapped = bytes(x ^ 254 for x in src)
    yield Frame("xor_bytes", (src,), b"!" * 257, (510,), True, mapped)
    yield Frame("xor_bytes", (src,), b"!" * 19, (510,), False, mapped[:19])
    yield Frame("xor_indexes", (src,), b"!" * 257, (), False, bytes(256) + b"!")

    cells = [0, 1, 65535, 65536, 0xFFFF1234] * 7
    fields = struct.pack("<35I", *cells)
    expanded = struct.pack("<35Q", *((v % 65536) or 65536 for v in cells))
    yield Frame("expand_dimensions", (fields,), bytes(280), (), True, expanded)
    yield Frame("expand_dimensions", (fields,), b"!" * 139, (), False, expanded[:136] + b"!!!")


def lookup_frames():
    codes = bytes([0x81] * 17 + list(range(16)))
    table = b"".join(struct.pack(">ff", -1, i + 0.5) for i in range(16))
    initial = b"!" * (len(codes) * 4)
    expected = b"".join(struct.pack("<f", 2 * (code & 15) + 1) for code in codes)
    yield Frame("lookup_scale", (codes, table), initial, (), True, expected)
    # A short table still commits all iterations before the first missing field.
    yield Frame("lookup_scale", (codes, table[:-1]), initial, (), False, expected[:-4] + b"!!!!")
    pair = struct.pack("<ff", 0, 2**64)
    bits = b"".join(struct.pack("<f", code & 1) for code in codes)
    yield Frame("lookup_pair", (codes, pair), initial, (0,), True, bits)
    squares = b"".join(struct.pack("<f", float("inf") if code & 1 else 0) for code in codes)
    yield Frame("lookup_pair", (codes, pair), initial, (1,), True, squares)
    yield Frame("lookup_pair", (codes, pair), initial[:-1], (1,), False, squares[:-4] + initial[-4:-1])

    # The last sum needs 33 or 65 bits. Only the wider inputs can overflow.
    for size in (4, 8):
        src = bytes(17 * size) + b"\xff" * size
        rhs = (1).to_bytes(size, "little") * 18
        last = struct.pack("<Q", 1 << 32) if size == 4 else b"!" * 8
        yield Frame(f"sum_u{size * 8}le", (src, rhs), b"!" * (18 * 8), (), size == 4,
                    struct.pack("<Q", 1) * 17 + last)

    keys = bytes(range(32)) + bytes([255])
    cells = bytes(range(256)) * 4
    selected = b"".join(cells[4 * k:4 * k + 4] for k in keys)
    yield Frame("lookup_cells", (keys, cells), initial, (), True, selected)
    yield Frame("lookup_cells", (keys, cells[:-1]), initial, (), False, selected[:-4] + b"!!!!")
    yield Frame("lookup_cells", (keys, cells), initial[:-1], (), False, selected[:-4] + b"!!!")

    yield Frame("lookup_after", (keys, cells), b"!!!!" + initial, (0,), True, b"!!!!" + selected)
    # The first product fits and the wrapping addition selects byte zero.
    # The next product overflows, so only the first cell is written.
    yield Frame("lookup_after", (keys, cells), initial, (2**62 - 1,), False, selected[:4] + initial[4:])


def ordered_frames():
    # Two packs and a partial last tile. The middle +1 rounds away
    # before cancellation, and no inactive lane changes the negative zero.
    a = struct.pack("<7f", 2**24, 1, -2**24, 2, 3, 4, 5)
    b = struct.pack("<f", -0.0) * 7
    c = struct.pack("<7f", *range(7))
    d = struct.pack("<f", .25) * 7
    e = struct.pack("<7f", *range(1, 8))
    expected = struct.pack("<5f", 14, -0.0, 21, 1.75, 28)
    dst = bytes([173]) * len(expected)
    yield Frame("ordered_sums", (a, b, c, d, e), dst, (7,), True, expected)
    yield Frame("ordered_sums", (a, b, c, d, e[:-1]), dst, (7,), False, dst)
    yield Frame("ordered_sums", (a, b, c, d, e), dst[:9], (7,), False, expected[:8] + dst[8:9])

    # The second product is used at 32 bits, but its input also
    # decides a comparison that can distinguish values above 2**32.
    values = [0.0, 1.0, 2.0, -1.0] * 5
    src = struct.pack("<20f", *values)
    result = []
    for x in values:
        bits, = struct.unpack("<I", struct.pack("<f", x + x))
        wide = bits * 9
        result.append((wide * 3 + 19) % 2**32 if wide >= 2**32 else 23)
    yield Frame("shared_product", (src,), bytes(len(src)), (len(values),), True, struct.pack("<20I", *result))

    # One dense seed per lane. The first nonzero cell can occur in the
    # second half of a probe word. Keep 2**24 + 1 - 2**24 in order.
    tile = bytes([173]) * 16
    zero = bytes(4 * 112)
    x = bytes(4 * 95) + struct.pack("<3f", 2**24, 1, -(2**24)) + bytes(4 * 14)
    y = bytes(4 * 111) + struct.pack("<f", 0.25)
    z = struct.pack("<f", -0.0) + zero[4:]
    answer = struct.pack("<4f", 0, 0, 0.25, 0)
    yield Frame("seeded_sums", (zero,) * 4, tile, (112,), True, bytes(16))
    yield Frame("seeded_sums", (x, zero, y, zero), tile, (112,), True, answer)
    yield Frame("seeded_sums", (z,) * 4, tile, (112,), True, bytes(16))
    yield Frame("seeded_sums", (x, zero, y, zero[:-1]), tile, (112,), False, tile)
    snan = struct.pack("<I", 0xff812345)
    yield Frame("seeded_sums", (snan,) * 4, tile, (1,), True, snan * 4)
    nan = struct.pack("<I", 0x7fc00000)
    yield Frame("seeded_sums", (zero[:-4] + nan, zero, y, zero), tile, (112,), True, nan + answer[4:])

    # A backward series crosses a partial final pack. The first column
    # normalizes opposite NaNs, the others add 2**24 + 1 - 2**24 in order.
    for cols in (3, 33):
        seed = snan + struct.pack("<f", 2**24) * (cols - 1)
        middle = nan + struct.pack("<f", 1) * (cols - 1)
        last = struct.pack("<f", -(2**24)) * cols
        src = b"_".join([last, middle, seed])
        pitch = len(seed) + 1
        args = (2 * pitch, 2**64 - pitch, 3)
        dst = bytes([173]) * len(seed)
        yield Frame("normalized_columns", (src,), dst, args, True, nan + bytes(len(seed) - 4))
        yield Frame("normalized_columns", (src[:-1],), dst, args, False, dst)

    for bits, fmt, high in ((32, "f", 2**24), (64, "d", 2**53)):
        def cells(*xs):
            return struct.pack("<" + fmt * len(xs), *xs)

        name = f"pairwise_sum{bits}"
        # Rounding before the second level gives zero. A left fold gives -1.
        dst = cells(high, 1, -high, -1)
        yield Frame(name, (), dst, (4,), True, cells(0, -high, -high, -1))
        yield Frame(name, (), cells(2, 3, 99), (3,), True, cells(104, 99, 99))
        nan = cells(float("nan"), 1)
        yield Frame(name, (), nan, (2,), True, nan)

        name = f"pairwise_columns{bits}"
        dst = cells(1, 2, 99, 3, 4, 99, 5, 6, 99, 0, 0)
        after = cells(9, 12, 99, 5, 6, 99, 5, 6, 99, 0, 0)
        yield Frame(name, (), dst, (4, 2, 3), True, after)
        odd = cells(1, 2, 99, 3, 4, 99, 5, -0.0)
        yield Frame(name, (), odd, (3, 2, 3), True, cells(9, 6, 99, 5, -0.0, 99, 5, -0.0))
        short = cells(1, 2, 99, 3)
        yield Frame(name, (), short, (2, 2, 3), False, cells(4, 2, 99, 3))

    # The first subtraction rounds back to -2**24. The negative
    # last input of the second row must stop before the missing third.
    for width in (15, 16, 17):
        dst = struct.pack("<f", -2**24) * width
        src = struct.pack(">f", 1) * width + b"pad" + struct.pack(">f", -2**24) * width
        words = (width, 4 * width + 3, 3)
        yield Frame("subtract_rows", (src,), dst, words, True, bytes(len(dst)))
        yield Frame("subtract_rows", (src[:-1],), dst, words, False, bytes(len(dst) - 4) + dst[-4:])

        offset = struct.pack(">f", 2**24)
        shifted = struct.pack("<f", -2**25) * width
        yield Frame("subtract_broadcast", (offset,), dst, (width,), True, shifted)
        yield Frame("subtract_broadcast", (offset,), dst[:-1], (width,), False, shifted[:-4] + dst[-4:-1])


def bit_frames():
    src = bytes((37*i) % 256 for i in range(65))
    seed = 2**64 - 1
    for start in (0, 17):
        bits = [1 << i if src[i] < 127 else 0 for i in range(start, 64)]
        expected = struct.pack("<QQ", (sum(bits) + seed) & seed, bits[-1])
        yield Frame("mark_bits", (src,), bytes(16), (seed, start), True, expected)
        twice = struct.pack("<QQ", (2 * sum(bits) + seed) & seed, bits[-1])
        yield Frame("mark_pair", (src,), bytes(16), (seed, start), True, twice)
    yield Frame("mark_bits", (src[:63],), bytes(16), (seed, 0), False, bytes(16))

    # The larger mask keeps a quiet NaN. The smaller mask turns this
    # particular payload into infinity and clears a fraction bit on 3.0.
    quiet = 0x7ff8000000000000
    src = struct.pack("<dddQ", -6, -5, 1, quiet) * 9
    for name, twice, special in (("magnitude_chain", 6, quiet),
                                  ("payload_chain", 4, 0x7ff0000000000000)):
        expected = struct.pack("<dddQ", 8, twice, twice, special) * 9
        yield Frame(name, (src,), bytes(len(src)), (), True, expected)
        yield Frame(name, (src,), bytes(137), (), False, expected[:136] + b"\0")

    # A store feeds the next row only in the forward order.
    dst = b"!" + bytes(34)
    full = 2**64 - 1
    yield Frame("mark_rows", (), dst, (1, 2, 1, 33), True, bytes([32, *range(34)]))
    yield Frame("mark_rows", (), dst, (33, 2, full, 33), True, bytes([32, 0]) + bytes([1]) * 33)
    # The third increment no longer fits a byte. Keep both writes and the pending row marker.
    yield Frame("mark_rows", (), b"!\xfdabc", (1, 2, 1, 3), False, b"\x02\xfd\xfe\xffc")
    # Invalid geometry refuses after the first marker. Empty windows ignore the displacement.
    yield Frame("mark_rows", (), dst, (1, 2, 1 << 63, 3), False, bytes(len(dst)))
    yield Frame("mark_rows", (), dst, (full, 0, 1 << 63, 3), True, b"\x02" + dst[1:])
    yield Frame("mark_rows", (), dst, (full, 2, 1, 0), True, dst)

    yield Frame("add_ratio", (), struct.pack("<9Q", *range(9)), (), True, struct.pack("<9Q", *range(2, 11)))
    values = [0x80000000, 0x7fffffff, 0xffffffff] * 11
    for limit in (1 << 32, 0x80000004):
        expected = struct.pack("<II", min(values), min(max(values), limit))
        yield Frame("extrema", (struct.pack("<33I", *values),), bytes(8), (limit,), True, expected)
    for name, read, write, offset in (("shrink", 4, 2, 0), ("shifted", 4, 2, 3), ("expand", 2, 4, 0)):
        src = bytes((i * 37) % 256 for i in range(4 * 67 + 1))
        after = bytearray(src)
        for i in range(67):
            x = int.from_bytes(after[i*read:(i+1)*read], "big")
            value = (x ^ (x >> 16)) & 0xffff
            start = offset + i * write
            after[start:start+write] = value.to_bytes(write, "little")
        for count in (67, 68):
            yield Frame(name, (), src, (count,), count == 67, bytes(after))

    src, after = bytearray(), bytearray()
    for k in [*range(65), 0xffffffff]:
        x = 0xfc911c03 ^ k
        src.extend(struct.pack("<II", k, x))
        field = x << k if k < 32 else 0
        product = x * x if k else x
        after.extend(struct.pack("<I", (field ^ product ^ (product >> 32)) & 0xffffffff))
    yield Frame("mix_fields", (bytes(src),), bytes(len(after)), (), True, bytes(after))
    peak = max(x for (x,) in struct.iter_unpack("<I", after))
    yield Frame("maximum_square", (bytes(src),), bytes(8), (), True, struct.pack("<Q", peak * peak))

    values = [7, 0, 15, 0x80000001, 0xabcdef01, 0xffffffff, 1] * 11
    src = struct.pack(f"<{len(values)}I", *values)
    for backward in (0, 1):
        after = bytearray()
        best = 0
        for value in reversed(values) if backward else values:
            score = ((value << 3) ^ (value - 7)) & 0xffffffff
            best = max(best, score if score <= 0xfffffff0 else 0)
            after.extend(struct.pack("<I", best))
        yield Frame("typed_peak", (src,), bytes(len(src)), (backward, 35), True, bytes(after))
        yield Frame("typed_peak", (src,), bytes(len(src)-1), (backward, 35), False, bytes(after[:-4]) + bytes(3))


def count_frames():
    words = [0, *(1 << i for i in range(64)), 0xfedcba9887654321]
    src = struct.pack(f"<{len(words)}Q", *words)
    after = bytes(64 - part.bit_length() for x in words for part in (x, x & 0xffffffff))
    yield Frame("count_prefix", (src,), bytes(len(after)), (), True, after)
    yield Frame("count_prefix", (src,), bytes(len(after) - 1), (), False, after[:-2] + b"\0")
    counts = [after[2*i] + (after[2*i+1] << 7) + (((x & -x).bit_length() - 1 if x else 64) << 14)
              for i, x in enumerate(words)]
    floats = struct.pack(f"<{len(words)}f", *counts)
    yield Frame("zero_counts", (src,), bytes(len(floats)), (), True, floats)

    words = [0x93f106ad8000ffc0 | k for k in range(65)]
    src = struct.pack(f"<{len(words)}Q", *words)
    for width, count in ((4, 15), (8, 63)):
        bias = int.from_bytes(src[:width], "little")
        shifted = []
        for x in words:
            y = x & 0xffffffff
            value = (x >> (x & 31)) ^ (y >> (x & 31)) ^ (y >> (x & 63))
            smaller = min(bias ^ y, y)
            shifted.append((value ^ (bias >> 16) ^ (y >> count) ^ smaller) & 0xffffffff)
        after = struct.pack(f"<{len(words)}I", *shifted)
        yield Frame("shift_fields", (src,), bytes(len(after)), (len(words), width), True, after)

    words = [0, 1, 1 << 32, 1 << 61, (1 << 63) - 1, 1 << 63, (1 << 64) - 1] * 8 + [1 << 62]
    folded = [x + (x >> 32) if (5*x) & (1 << 63) else (x << 31) ^ (x >> 31) for x in words]
    src = struct.pack(f"<{len(words)}Q", *words)
    after = struct.pack(f"<{len(words)}I", *(y & 0xffffffff for y in folded))
    yield Frame("fold_words", (src,), bytes(len(after)), (len(words),), True, after)

    deltas = [257 * i + 1 for i in range(49)]
    src = struct.pack(">49H", *deltas)
    initial = [i / 2 for i in range(49)]
    initial[3] = -float("inf")
    initial[34] = float("inf")
    dst = b"!" + struct.pack("<49f", *initial)
    after = b"!" + struct.pack("<49f", *(x + d for x, d in zip(initial, deltas)))
    yield Frame("add_deltas", (src,), dst, (49, 1), True, after)
    yield Frame("add_deltas", (src[:67],), dst, (49, 1), False, after[:133] + dst[133:])
    # One element ahead, each read sees the previous sum until the last store refuses.
    prefix = dst[:5] + struct.pack("<48f", *accumulate(deltas[:-1]))
    yield Frame("add_deltas", (src,), dst, (49, 5), False, prefix)


def conversion_frames():
    # (1 + 2^-23) * (1 - 2^-40) cancels to zero if rounded before adding.
    src = struct.pack("<I", 0x3f800001) * 33
    yield Frame("wide_fma", (src,), bytes(132), (0x3fefffffffffe000, 0xbff000001ffff000),
                True, struct.pack("<f", -(2**-63)) * 33)
    # Two output streams can overlap later laps or refuse partway through a lap.
    values = [-0.0, 7.0, -2.5] * 11
    divisors = [2.0, 3.0, -7.0] * 11
    rhs = struct.pack("<33d", *divisors)
    src = struct.pack("<33d", *values)
    for base, size in ((265, 397), (265, 358), (57, 264)):
        dst = bytes([173]) * size
        after = bytearray(dst)
        for i, value in enumerate(values):
            struct.pack_into("<d", after, 8*i, value / divisors[i])
            if base + 4*(i+1) > size:
                break
            after[base+4*i:base+4*(i+1)] = src[8*i+4:8*(i+1)][::-1]
        yield Frame("split_ratio", (src, rhs), dst, (33, base), base+132 <= size, bytes(after))
    # Unsigned counts straddle the signed limit. The low bits fit a signed operand.
    counts = [0, 1, 0x7fffffff, 0x80000000, 0xffffffff] * 7
    src = struct.pack("<35I", *counts)
    after = struct.pack("<35d", *(n + (n & 127) / 2 for n in counts))
    yield Frame("scaled_counts", (src,), bytes(len(after)), (35,), True, after)
    # The first stream reaches 2^53. The second also exercises rounding and wrap.
    words = [0, 2**32, 2**53-1, 2**53, 2**53+2, 2**63, 2**64-1] * 5
    src = struct.pack("<35Q", *words)
    for name, width in (("exact_count", 53), ("rounded_count", 64)):
        after = struct.pack("<35d", *((w % 2**width + 1) % 2**64 for w in words))
        yield Frame(name, (src,), bytes(len(after)), (35,), True, after)
    for width in (8, 16, 32):
        half = 1 << (width - 1)
        raw = [0, 1, half - 1, half, half + 1, 2 * half - 1] * 6
        after = struct.pack("<36I", *([0, 1, half - 1, half, half - 1, 1] * 6))
        yield Frame(f"magnitude{width}", (struct.pack("<36I", *raw),), bytes(len(after)), (36,), True, after)
    after = struct.pack("<I", 255) * 32
    yield Frame("wide_min", (struct.pack("<I", 257) * 32,), bytes(len(after)), (32,), True, after)

    # The two halfway cases round in opposite directions in binary32.
    values = [-2**31, -16777219, -16777217, -1, 0, 1, 16777217, 16777219, 2**31 - 1] * 4
    raw = struct.pack("<36i", *values)
    after = struct.pack("<36f", *values)
    yield Frame("signed_input", (raw,), bytes(len(after)), (36,), True, after)
    after = b"".join(struct.pack("<2f", abs(x), x) for x in values)
    yield Frame("signed_pair", (raw,), bytes(len(after)), (36,), True, after)

    # Both operands carry high bits. The shift sign-extends its 32-bit result.
    words = [0xabc0000000000000 | x for x in (1, 30, 0x40000000, 0x8000001e, 0xffffffff)] * 7
    raw = struct.pack("<35Q", *words)
    for name, variable in (("signed_product", False), ("shifted_product", True)):
        values = [ct.c_int32(x * 3).value >> ((x + 1) % 32 if variable else 0) for x in words]
        after = struct.pack("<35f", *values)
        yield Frame(name, (raw,), bytes(len(after)), (35,), True, after)

    # Toggle signs without quieting signaling NaNs or discarding payloads.
    raw = [0, 0x80000000, 1, 0xff800000, 0x7fa00001, 0xffc00004] * 6
    flags = bytes([1, 1, 0, 1, 1, 0] * 6)
    after = struct.pack("<36I", *(x ^ (m << 31) for x, m in zip(raw, flags)))
    yield Frame("reflect_samples", (flags,), struct.pack("<36I", *raw), (36,), True, after)
    # At this f32 midpoint, converting the next integer through f64 loses the low bit.
    mid = 2**53 + 2**29
    values = [0, mid, mid+1, -mid, -mid-1, -2**63, 2**63-1] * 5
    rounded = [0, 0x5a000000, 0x5a000001, 0xda000000, 0xda000001, 0xdf000000, 0x5f000000] * 5
    after = struct.pack("<35I", *rounded)
    yield Frame("signed_count", (struct.pack("<35q", *values),), bytes(len(after)), (35,), True, after)

    raw = [0, 8, 0x100, 0x125, 0xff10, 0x80000000, 0xffffffff] * 5
    capped = [min(128, ((v & 0x800000ff) - ((v >> 8) & 255)) % (1 << 64)) for v in raw]
    after = struct.pack("<35f", *capped)
    yield Frame("clipped_delta", (struct.pack("<35I", *raw),), bytes(len(after)), (35,), True, after)

    # Rounding sqrt(6) before the reciprocal would change the final bit.
    for length in (33, 19):
        src = struct.pack("<f", 6) * length
        after = struct.pack("<I", 0x3ed105ec) * length + bytes(4 * (33 - length))
        yield Frame("wide_root", (src,), bytes(132), (33,), length == 33, after)
    for raw, root in ((1 << 63, 0), (1, 0), (0xbff0000000000000, 0x3ff6a09e667f3bcd),
                      (0xfff0000000000000, 0x7ff0000000000000)):
        yield Frame("magnitude", (), bytes(8), (raw,), True, root.to_bytes(8, "little"))


def conditional_frames():
    dst = bytes([173]) * 33
    source = bytes([3]) * 17 + bytes((0, 2, 6)) + bytes([3]) * 13
    yield Frame("exponent_map", (source,), dst, (0, 0xc0000000), True,
                bytes([127]) * 17 + bytes((255, 0, 128)) + bytes([127]) * 13)
    for origin, byte, exponent in ((2**32-1, 1, 143), (2**64-1, 0, 159)):
        yield Frame("exponent_map", (bytes([byte]) * 33,), dst, (origin, 0), True, bytes([exponent]) * 33)
    yield Frame("carried_fenv", (bytes([1]) * 33,), dst, (), True, bytes([1]) * 33)
    src, extra = bytes([3]) * 33, bytes([128]) * 17
    yield Frame("optional_payload", (src, b""), dst, (9,), True, bytes([12]) * 33)
    yield Frame("optional_payload", (src, extra), dst, (6,), False, bytes([137]) * 17 + dst[17:])
    yield Frame("alternating_payload", (src, extra), dst, (6,), False, bytes((137, 10)) * 9 + dst[18:])
    cells = bytes(range(68))
    halves = [bytes(2) + cells[i:i + 2] for i in range(0, 34, 2)]
    yield Frame("payload_width", (cells[:34],), bytes(68), (1,), True, b"".join(halves))
    yield Frame("payload_width", (cells[:-1],), bytes(68), (0,), False, cells[:64] + bytes(4))
    mixed = [halves[i // 4] if i % 8 else cells[i:i + 4] for i in range(0, 68, 4)]
    yield Frame("alternating_width", (cells,), bytes(68), (0,), True, b"".join(mixed))

    yield Frame("selected_inputs", (b"", bytes((2, 0)) * 17), bytes(68), (1, 0, 0, 0),
                True, bytes((3, 0)) * 34)
    yield Frame("selected_inputs", (bytes(47), b""), bytes(68), (0, 2, 34, 0),
                False, bytes((1, 0)) * 23 + bytes(22))
    yield Frame("selected_inputs", (b"", bytes(68)), bytes(70), (1, 0, 34, 2),
                True, struct.pack("<35H", *range(35)))
    # The shared input matches row zero, then trails the output by one cell.
    yield Frame("selected_inputs", (bytes(68), b""), bytes(68), (0, 2, 32, 0),
                True, bytes((1, 0)) * 17 + struct.pack("<17H", *range(2, 19)))
    source = struct.pack("<17I", *(i | (i+17) << 16 for i in range(17)))
    halves = struct.pack("<34H", *range(34))
    for name, args in (("split_halves", (34, 17)), ("split_views", (34, 0, 17))):
        yield Frame(name, (source,), bytes(68), args, True, halves)
        yield Frame(name, (source,), bytes(67), args, False, halves[:66] + bytes(1))
    yield Frame("split_views", (source,), bytes(12), (6, 0, 3), True, struct.pack("<6H", 0, 1, 2, 17, 18, 19))
    yield Frame("split_views", (source,), bytes(15), (8, 1, 4), False, struct.pack("<7HB", 0, 1, 2, 3, 0, 18, 19, 0))
    # A later lap can read the other plane. A short second write
    # retains the first write of that same lap.
    for start, count, size in ((0, 32, 256), (0, 40, 320), (0, 32, 198),
                               (1 << 62, 16, 192), (0, 1 << 63, 256)):
        before = (struct.pack("<f", 2) * 80)[:size]
        after = bytearray(before)
        ok = True
        for j in range(count):
            x, = struct.unpack_from("<f", after, 4*j)
            struct.pack_into("<f", after, 4*j, x*x)
            if 128 + 4*(j+1) > size:
                ok = False
                break
            struct.pack_into("<f", after, 128 + 4*j, x + x*x)
        yield Frame("square_planes", (), before, (start, start + count), ok, bytes(after))
    a, b, canonical = (struct.pack("<I", word) for word in (0xff801234, 0x7fcabcde, 0x7fc00000))
    yield Frame("selected_sum", (a * 33, b * 33), bytes(132), (0,), True, canonical * 33)
    one, two, three = (struct.pack("<f", x) for x in (1, 2, 3))
    yield Frame("selected_sum", (b"", two * 17), one * 33, (1,), False, three * 17 + one * 16)
    cleaned = [x & 128 if (x & 127) < 23 else x for x in range(256)]
    after = bytes((0 if (x & 127) > 63 else x) ^ ((x & 127) > 17) for x in cleaned)
    yield Frame("threshold_mask", (bytes(range(256)),), bytes(256), (), True, after)
    key, bits = 2**64 - 17, 0x80000075
    mapped = bytes((((((x + key) * key - key) & bits) + key) & 255) for x in range(33))
    yield Frame("nested_masks", (bytes(range(33)),), dst, (key, bits), True, mapped)
    for bias in (256, 2**64 - 17):
        for count in (0, 1, 16, 23, 33):
            sums = [(bias + i) % 2**64 for i in range(count)]
            yield Frame("retain_full", (bytes(range(33)),), dst[:count], (bias,), True,
                        bytes(v & 255 for v in sums), sums[-1] if sums else 0)
    data = bytes(34) + b"!"
    yield Frame("retain_shifted", (), data, (0, 0, 65537), True, data, 0)
    yield Frame("retain_shifted", (), data, (0, 18, 65537), True, bytes((1, 0)) * 17 + b"!", 65537)
    # The last choice reads the original halfword before the in-place store.
    yield Frame("retain_shifted", (), b"\x00\x01" * 17, (0, 17, 2**40 + 1), True,
                b"\x01\xff" * 17, 2**40 - 255)
    # Each store supplies the next read. The last complete word is 16 + 65536.
    yield Frame("retain_shifted", (), data, (2, 18, 65537), True, struct.pack("<17H", *range(17)) + b"!", 65552)
    for n in (0, 17, 33):
        mapped = bytes([0xd9]) * n + dst[n:] if n else src
        yield Frame("present_payload", (b"!" + src, bytes([128]) * n), dst,
                    (1, 0x800000000000005a), n != 17, mapped)
    words = bytes(range(1, 35))
    fill = b"!" * 38
    yield Frame("endpoint_payload", (b"!" + words,), fill[:36], (1,), True, words + bytes(2))
    yield Frame("endpoint_payload", (b"!" + words,), fill, (1,), False, words + bytes(2) + b"!!")
    yield Frame("endpoint_payload", (b"!" + words[:-1],), fill, (1,), False, words[:32] + fill[32:])
    folded = bytes([252]) * 17 + bytes([3]) * 16
    yield Frame("conditional_map", (folded,), dst, (252,), True, bytes([3]) * 33)
    yield Frame("conditional_map", (folded,), dst, (3,), False, bytes([3]) * 17 + dst[17:])
    src = bytes((3, 252)) * 17
    # Both branches feed sqrt(1). The rejected marker is only tested in the low branch.
    yield Frame("sample_map", (src,), dst, (33, 252, 0xc0000000), True, bytes([127]) * 33)
    for first in (0, 1, 15, 16, 17, 32):
        src = bytes([3]) * first + bytes(33 - first)
        yield Frame("sample_map", (src,), dst, (33, 0, 0xc0000000),
                    False, bytes([127]) * first + dst[first:])


def packed_frames():
    mask = 2**64 - 1
    for size, first, stop, read_base, write_base in (
        (144, 1, 19, 0, 64),       # odd chroma phase with disjoint physical ranges
        (65, 0, 17, 0, 0),         # final field has only its first byte in range
        (128, 0, 32, 1, 0),        # earlier packed writes feed later scalar reads
        (80, 2, 9, mask, mask-7),  # both wrapped origins land inside the view
    ):
        initial = bytes((37*i + 19) % 256 for i in range(size))
        after = bytearray(initial)
        ok = True
        for i in range(first, stop):
            src = (read_base + (i >> 1)) & mask
            dst = (write_base + 4*i) & mask
            if src >= size or dst + 4 > size:
                ok = False
                break
            after[dst:dst+4] = bytes((after[src], 0x11, 0x22, 0x33))
        yield Frame("packed_cells", (), initial, (first, stop, read_base, write_base), ok, bytes(after))


def interleaved_frames():
    # The late read can see the preceding record, the current stamp, or a disjoint stream.
    for base, size in ((2, 136), (5, 136), (136, 268), (136, 228)):
        dst = bytes(i % 256 for i in range(size))
        after = bytearray(dst)
        for i in range(33):
            pos = 4*i
            after[pos+4:pos+6] = bytes([0x71, i])
            if pos + base >= size:
                break
            after[pos+6] = after[pos+base]
        yield Frame("stamp_pairs", (), dst, (base, 33), base + 32*4 < size, bytes(after))

    src = bytes(range(1, 34))
    for size, reject in ((264, 0), (264, 19), (167, 0)):
        # A call validates all eight bytes before its first store. A marker
        # refusal publishes the high field and keeps the low field pristine.
        dst = bytes([173]) * size
        after = bytearray(dst)
        for i, value in enumerate(src[:size//8]):
            after[8*i+4:8*i+6] = value.to_bytes(2, "big")
            if value == reject:
                break
            after[8*i+1] = value
        ok = size >= 8*len(src) and reject not in src
        yield Frame("scatter", (src,), dst, (len(src), reject), ok, bytes(after))

        # Read the value in the first byte of the same record.
        initial = bytearray(dst)
        initial[::8] = after[::8] = src[:len(initial[::8])]
        yield Frame("scatter_in_place", (), bytes(initial), (len(src), reject), ok, bytes(after))


def planar_frames():
    fixtures = CORE.parent / "benchmarks/cases/ports/ffmpeg/swscale/video_swscale_planar"
    frame = (fixtures / "yuv420-rgb0.input").read_bytes()
    stock = (fixtures / "yuv420-rgb0.stock").read_bytes()
    # Extend two stock rows to an odd width and pad their physical pitches.
    y = frame[:16] + b"\xf1\xf2\xf3" + frame[16:32] + b"\xf4"
    u, v = frame[192:200] + b"\xf5", frame[240:248] + b"\xf6"
    dst = bytes([173]) * 140
    yield Frame("planar_rows", (y, u, v), dst, (), True,
                stock[:64] + dst[64:72] + stock[64:128] + dst[136:], 140)
    for reads, out in (((y, u[:-1], v), dst), ((y, u, v), dst[:-1])):
        yield Frame("planar_rows", reads, out, (), False, out)


def check_typed_tables(image):
    keys = bytes([*range(31), 255])
    word = ct.c_uint32
    initial = bytes([173]) * (4 * len(keys))
    table = (word * 256)(*(i * 0x01010101 for i in range(256)))
    view = [ct.c_void_p, ct.c_size_t]
    for sliced, call in [(False, image.vive_test_lookup_fixed), (True, image.vive_test_lookup_slice)]:
        call.argtypes = [*view, *(view if sliced else [ct.c_void_p]), *view]
        call.restype = ct.c_bool
        for count in ([17, 255, 256] if sliced else [256]):
            args = (table, count) if sliced else (table,)
            for size in (len(initial) - 5, len(initial)):
                dst = ct.create_string_buffer(initial, len(initial))
                ok = call(keys, len(keys), *args, dst, size)
                prefix = bytearray()
                for key in keys:
                    if key >= count or len(prefix) + 4 > size:
                        break
                    prefix.extend(bytes([key]) * 4)
                assert ok == (len(prefix) == len(initial))
                assert dst.raw == prefix + initial[len(prefix):]
            before = bytes(table)
            assert not call(keys, len(keys), *args, ct.byref(table, 4), len(initial))
            assert bytes(table) == before

    # An unused lookup can still refuse before the next floating-point store.
    repeat = image.vive_test_check_table_repeat
    repeat.argtypes = [*view, *view, ct.c_uint64]
    repeat.restype = ct.c_bool
    dst = ct.create_string_buffer(struct.pack("<16f", *([1.0] * 16)), 64)
    assert not repeat(table, 3, dst, 64, 2)
    assert struct.unpack("<16f", dst.raw) == (2.0,) * 3 + (1.0,) * 13


def check_effects(image):
    check_typed_tables(image)
    # A destination inside a complete table would change later lookups.
    table = ct.create_string_buffer(bytes(range(128)))
    before = table.raw
    assert not image.vive_test_lookup_scale(bytes(16), 16, table, 128, ct.byref(table, 4), 64)
    assert table.raw == before

    for probe, message in (
        (image.refused_tap_sets_overflow, "first tap lost overflow before a short second read"),
        (image.converted_row_flags, "inexact flags differ on completed and refused rows"),
        (image.lookup_pair_flags, "table results lost arithmetic flags before masking"),
        (image.refusal_preserves_fp_state, "FP state changed after a refused lane"),
        (image.committed_domain_matches_libm, "committed sqrt domain state differs from scalar libm"),
        (image.wide_root_flags, "mixed precision changed a committed or refused FP effect"),
        (image.domain_root_flags, "sqrt of a sum of squares lost rounding or sticky flags"),
        (image.carried_sqrt_sets_invalid, "lost the FP effect of a dropped loop-carried sqrt"),
    ):
        probe.restype = ct.c_bool
        assert probe(), message


def fixture(_work):
    maps = [*row_frames(), *channel_frames(), *cell_frames(), *lookup_frames(), *ordered_frames(),
            *bit_frames(), *count_frames(), *conversion_frames(), *conditional_frames()]
    alternate = None
    if sys.platform == "linux" and platform.machine() == "x86_64":
        alternate = (maps, ("-march=x86-64", '-DVIVE_TARGET_CLONES="avx512f"', "-Werror=psabi"))
    cases = [*maps, *packed_frames(), *interleaved_frames(), *planar_frames()]
    return Fixture(HERE / "maps.vive", cases, alternate=alternate,
                   extra_workers=("lookup_fixed", "lookup_slice", "check_table_repeat"),
                   extra_sources=(HERE / "float_state.c",), probe=check_effects)


if __name__ == "__main__":
    run(fixture)
