"""Check ordered reductions, counts and conversions across lane widths."""
import ctypes as ct
from itertools import accumulate
import struct

from runner import Frame, map_fixture, run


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
    # The packed i64 path also rounds 32-bit magnitudes with mixed signs.
    counts = [-2**32 + 1, *values[1:8], 2**32 - 1] * 4
    yield Frame("signed_count", (struct.pack("<36q", *counts),), bytes(len(after)),
                (36,), True, struct.pack("<36f", *counts))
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


def fixture(_work):
    return map_fixture([*ordered_frames(), *count_frames(), *conversion_frames()])


if __name__ == "__main__":
    run(fixture)
