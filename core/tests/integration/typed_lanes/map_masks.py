"""Check predicates, bit operations and the bytes committed on each exit."""
import struct

from runner import Frame, map_fixture, run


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


def conditional_frames():
    dst = bytes([173]) * 33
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


def fixture(_work):
    return map_fixture([*bit_frames(), *conditional_frames()])


if __name__ == "__main__":
    run(fixture)
