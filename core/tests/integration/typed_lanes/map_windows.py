"""Check byte and cell windows, interleaved records and planar rows."""
import struct

from runner import CORE, Frame, map_fixture, run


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
    yield Frame("flag_cells", (), cells, (1, 3), True, marked)
    yield Frame("flag_cells", (), cells[:-1], (1, 4), False, marked[:-1])
    yield Frame("flag_cells", (), cells, (1 << 62, (1 << 62) + 1), False, cells)
    yield Frame("flag_cells", (), b"", (5, 4), True, b"")
    flags = b"\1\0\0\0\0" * 2 + b"\1\0\0"
    yield Frame("flag_records", (), bytes(13), (3,), True, flags)
    yield Frame("flag_records", (), bytes(13), (4,), False, flags)
    yield Frame("flag_records", (), bytes(12), (3,), False, flags[:10] + bytes(2))
    for stop in (4, 5):
        yield Frame("mark_cells", (), cells, (1, stop), True, marked, 8 * 17 + 10)
    yield Frame("mark_cells", (), cells[:-1], (1, 4), False, marked[:-1])
    yield Frame("mark_cells", (), cells, (1 << 62, (1 << 62) + 1), False, cells)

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


def fixture(_work):
    return map_fixture([*row_frames(), *cell_frames()],
                       native_only=[*packed_frames(), *interleaved_frames(), *planar_frames()])


if __name__ == "__main__":
    run(fixture)
