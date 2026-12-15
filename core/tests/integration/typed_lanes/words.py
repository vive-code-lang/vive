"""Check packed words, pitched rows and record fields in native and portable C."""
from itertools import accumulate
import struct

from runner import HERE, Fixture, Frame, run


def paired_frames():
    full = 2**64 - 1
    for name, width in (("paired_half", 2), ("paired_mask", 4)):
        initial = bytes((i * 37 + 19) & 255 for i in range(384))
        last = len(initial) - 31 * width
        # Disjoint, in-place, overlapping, unpadded and truncated rows.
        for args in [(0, 128, 256, 0, 16), (1, 133, 133, 3, 16), (0, 128, 8, 0, 17),
                     (0, 256, 31 * width, 0, 16), (full - 3, 128, 256, 2, 18),
                     (last, 0, 128, 0, 16), (last + 1, 0, 128, 0, 16), (0, 128, 371, 0, 16)]:
            source, mask, output, first, limit = args
            data = bytearray(initial)
            ok = True
            for i in range(first, limit):
                pos = width * i
                a = (source + 2 * pos) & full
                b, dst = mask + pos, output + pos
                if max(a, b, dst) + width > len(data):
                    ok = False
                    break
                x, y = data[a:a+width], data[b:b+width]
                data[dst:dst+width] = bytes(i ^ j for i, j in zip(x, y))
            yield Frame(name, (), initial, args, ok, bytes(data))


def pitched_frames():
    full = 2**64 - 1
    initial = bytes((i * 37 + 19) & 255 for i in range(1024))
    def result(stride, rows, pitch, source, mask, output, first, count,
               px=None, py=None, src=None, dst=initial):
        data = bytearray(dst)
        if src is None:
            src, px, py = data, pitch, pitch
        last = bytes(4)
        for row in range(first, rows):
            for i in range(count):
                x = (source + row*px + stride*i) & full
                y = (mask + row*py + 4*i) & full
                z = (output + row*pitch + 4*i) & full
                if x + 4 > len(src) or max(y, z) + 4 > len(data):
                    return False, bytes(data)
                last = bytes(a ^ b for a, b in zip(src[x:x+4], data[y:y+4]))
                data[z:z+4] = last
        data[:4] = last
        return True, bytes(data)

    # Independent windows within rows can still overlap across consecutive rows.
    for args in [(3, 257, 1, 129, 193, 0, 16), (3, 48, 0, 128, 128, 1, 16),
                 (3, -257 & full, 516, 648, 720, 0, 16), (3, 0, 0, 136, 136, 0, 17),
                 (1, full, 900, 0, 128, 0, 16), (5, 224, 0, 128, 192, 0, 16),
                 (2, 128, 2, 133, 10, 0, 16), (3, 8, full-3, 128, 192, 1, 15),
                 (4, 2**63, 0, 128, 192, 0, 16), (2, full, 0, 128, 192, 0, 0)]:
        for name, stride in (("pitched_mask", 8), ("dense_mask", 4)):
            ok, after = result(stride, *args)
            yield Frame(name, (), initial, args, ok, after)

    # Exact output, descending wide records and a mask that crosses the output.
    # The last input may lack padding or end within the field itself.
    for nx, nd, args in [
            (128, 64, (1, 64, 0, 0, 0, 0, 16, 128, 64)),
            (384, 192, (3, 64, 256, 0, 0, 0, 16, -128 & full, 64)),
            (128, 192, (3, 64, 0, 0, 0, 0, 16, 0, 60)),
            (252, 128, (2, 64, 0, 0, 0, 0, 16, 128, 64)),
            (251, 128, (2, 64, 0, 0, 0, 0, 16, 128, 64)),
    ]:
        src, dst = initial[:nx], initial[:nd]
        ok, after = result(8, *args, src=src, dst=dst)
        yield Frame("split_mask", (src,), dst, args, ok, after)


def field_frames():
    raw = bytes(range(256))
    signed = struct.unpack("256b", raw)
    halves = struct.unpack("<256h", raw * 2)
    sums = struct.pack("<256q", *(abs(a) + b for a, b in zip(signed, halves)))
    yield Frame("signed_cells", (raw * 2,), bytes(len(sums)), (256,), True, sums)

    fields = struct.pack("<256I", *(0xABCDFF00 | b for b in raw))
    shifted = struct.pack("<256f", *(v >> 1 for v in signed))
    yield Frame("signed_float", (fields,), bytes(len(shifted)), (256,), True, shifted)

    # The one-bit caller folds the selector and forwards the field position.
    source = bytes(range(68))
    before = bytes([255]) * 17
    for name, words, shift, mask in (("extract_bit", (35, 17), 3, 1),
                                     ("extract_field", (35, 4, 0, 17), 12, 15),
                                     ("extract_field", (35, 4, 1, 17), 0, 15)):
        expected = bytes((x >> shift) & mask for x, in struct.iter_unpack("<I", source))
        yield Frame(name, (source,), before, words, True, expected)
        yield Frame(name, (source[:-1],), before, words, False, expected[:-1] + before[-1:])

    # The first two reverse addresses fit. The third checked product overflows.
    yield Frame("checked_reverse", (bytes(range(32)),), bytes(32), (31,),
                False, bytes([31, 30]) + bytes(30))

    full = 2**64 - 1
    for name, size, ss, ds in (("take_half", 2, 4, 2), ("put_half", 2, 2, 4),
                               ("copy_half", 2, 4, 4), ("take_word", 4, 8, 4),
                               ("reverse_out", 4, 4, -4), ("reverse_in", 4, -4, 4),
                               ("reverse_both", 6, -6, -6), ("reverse_odd", 6, 6, -6)):
        # A short last pair may still contain its entire low field. Complete
        # previous writes and preserve every live byte between those fields.
        for first, source_tail, target_tail, count in (
                (0, 0, 0, 31), (0, -1, 0, 31), (0, 0, -1, 31), (0, 0, 0, 32),
                (3, 1, 1, 31), (full - 31, 4, 4, 31)):
            src = bytes(range(1 + abs(ss) * 30 + size + source_tail))
            dst = bytes(reversed(range(1 + abs(ds) * 30 + size + target_tail)))
            origin = (1 - 30 * min(0, ss) - first * ss) & full
            target = (1 - 30 * min(0, ds) - first * ds) & full
            out = bytearray(dst)
            ok = True
            for i in range(first, first + count):
                x, y = (origin + ss * i) & full, (target + ds * i) & full
                if x + size > len(src) or y + size > len(dst):
                    ok = False
                    break
                out[y:y + size] = src[x:x + size]
            yield Frame(name, (src,), dst, (origin, target, first, first + count), ok, bytes(out))


def word_frames():
    cells = [0, 1, 32767, 32768, 32769, 17, 2, 65535] * 2
    source = b"!" + struct.pack("<16H", *cells)
    for key in (0, 1, 32767, 65537):
        bits = sum(1 << i for i, v in enumerate(cells) if key <= (v & 32767))
        yield Frame("threshold_flags", (source,), bytes(4), (key,), True, struct.pack("<2H", bits, cells[-1]))
    yield Frame("threshold_flags", (source[:-1],), bytes(4), (1,), False, bytes(4))
    """Compare paired division and wide arithmetic with Python integers."""
    src = struct.pack("<6I", 0xffffffff, 0x80000000, 7, 0, 9, 3)
    before = bytes([0xa7]) * len(src)
    first = struct.pack("<2I", 1, 0x7fffffff)
    yield Frame("divide_pairs", (src,), before, (), False, first + before[8:])
    for k in (4, 8):
        name, high = f"divide_row_{8*k}", (1 << (8*k)) - 1
        cells = (0, 1, 6, 7, 8, high//2, high//2+1, high-1, high) * 4
        pack = lambda xs: b"".join(x.to_bytes(k, "little") for x in xs)
        src = pack(cells)
        for d in (1, 2, 3, 7, 0x80000001, 0xffffffff, 2**32+1, 2**64-1):
            out = pack(v for x in cells for v in divmod(x, d))
            for end in (len(out), len(out)-k+1):
                fit = end//k*k
                before = bytes([0xa7])*end
                yield Frame(name, (src,), before, (d,), end == len(out), out[:fit] + before[fit:])
        yield Frame(name, (src,), bytes(k), (0,), False, bytes(k))
    import random
    rng = random.Random(17)
    full = 2**64 - 1
    # The large row wraps both byte origins. The short input publishes 40 bytes
    # into the same destination interval before refusing the final read.
    out = bytes(6) + bytes(n for n in range(4, 24) for _ in range(2)) + bytes(4)
    for row, count in [(3, 40), ((1 << 63) + 3, 41)]:
        yield Frame("double_row", (bytes(range(24)),), bytes(50), (row, count), count == 40, out)
    limits = bytes(range(65, 200))
    src = bytes((n * 5 + 2) % 256 for n in limits)
    bins = bytes(min(((x - (c & 127)) & full) >> 2, c >> 3) for x, c in zip(src, limits))
    yield Frame("distance_bins", (src, limits), bytes(len(bins)), (), True, bins)
    yield Frame("distance_bins", (src[:-1], limits), bytes(len(bins)), (), False, bins[:-1] + bytes(1))
    # Carries cross vector boundaries. On a shifted write, the next
    # group must see the bytes published by its predecessor.
    for cell, size in (("u8", 1), ("u16le", 2), ("u32le", 4)):
        bank = bytes((i * 37 + 3) % 256 for i in range(53 * size))
        limit = (1 << (8 * size)) - 1
        for name, op in (("and", int.__and__), ("or", int.__or__), ("xor", int.__xor__)):
            for args in [
                (0, 0, 49, limit, limit), (0, 1, 33, 11, 0), (1, 0, 33, 83, 42),
                (0, 16, 50, 9, 0), (16, 0, 50, 25, 0), (0, 0, 32, full, 0),
                (0, 0, 17, limit + 1, 2 * limit + 1), (0, 0, 17, 10, full),
            ]:
                src, dst, count, state, mask = args
                out = bytearray(bank)
                ok = True
                for i in range(count):
                    if max(src, dst) + size > len(out):
                        ok = False
                        break
                    state = op(state, int.from_bytes(out[src:src + size], "little"))
                    if state ^ mask > limit:
                        ok = False
                        break
                    out[dst:dst + size] = (state ^ mask).to_bytes(size, "little")
                    src += size
                    dst += size
                yield Frame(f"running_{name}_{cell}", (), bank, args, ok, bytes(out), state if ok else None)
    # The first ordinal replaces an incoming seed only when it is zero.
    for name, size, join in (("total", 1, int.__add__), ("difference", 2, int.__sub__),
                             ("product", 4, int.__mul__), ("least", 2, None),
                             ("product64", 8, int.__mul__), ("total64", 8, int.__add__),
                             ("compare", 1, None), ("toggle", 8, None)):
        bank = bytes((i * 74 + 3) % 256 for i in range(67 * size))
        bits = (1 << (8 * size)) - 1
        sign = (bits + 1) >> 1
        if name in ("compare", "toggle"):
            values = [sign] + [1] * 17 + [0, sign, 0, 1, 1, 1, bits] * 7
            bank = b"".join(v.to_bytes(size, "little") for v in values)
        inputs = [
            (0, 0, 0, 61, 17, sign), (1, 1, 1, 64, full, sign),
            (0, 1, 2, 65, 3, 0), (0, 16, 3, 70, sign, sign),
            (0, 0, 3, 61, 1, sign), (0, 0, 0, 64, full, 0), (0, 0, 0, 64, 17, 1),
            (0, 0, 0, 61, 0, sign), (16, 0, 0, 70, 0, full), (0, 0, 4, 4, full, 0),
        ]
        if name == "compare":
            inputs += [
                (0, 1, 0, 71, 17, 2), (2, 0, 1, 61, full, 4), (0, 0, 0, 65, 0, 3),
                (0, 1, 0, 71, 17, 5), (2, 0, 1, 61, full, 1),
            ]
        for src, dst, first, limit, seed, flip in inputs:
            args = (src, dst, first, limit, seed, flip)
            state, ok = seed, True
            out = bytearray(bank)
            for i in range(first, limit):
                r, w = src + size * i, dst + size * i
                if max(r, w) + size > len(out):
                    ok = False
                    break
                x = int.from_bytes(out[r:r + size], "little")
                if i == 0:
                    state = x
                elif name == "compare":
                    if flip == 0:
                        state = int(state == x)
                    elif flip == 1:
                        state = ~state & 255
                    elif flip == 2:
                        state = (state << (x & 63)) & 255
                    elif flip == 3:
                        state = ((state >> (x & 63)) + x) & 255
                    elif flip == 4:
                        state = (state >> (x & 63)) & 255
                    elif flip == 5:
                        state = (state + 37) & 255
                    elif flip == 128:
                        state = int((state ^ flip) < (x ^ flip))
                    else:
                        state = ((state >> 1) + x) & 255
                elif name == "toggle":
                    state = int(bool(state) != bool(x))
                elif join is None:
                    state = min((x, state), key=lambda k: k ^ flip)
                else:
                    state = join(state, x) & bits
                change = 0 if name == "compare" and not seed else flip
                out[w:w + size] = ((state ^ change) & bits).to_bytes(size, "little")
            yield Frame(f"prefix_{name}", (), bank, args, ok, bytes(out), state if ok else None)
    # A new peak at a group boundary, then a group whose peak never changes.
    raw = [3] * 16 + [91, 4] * 17 + [100]
    flipped = 1 << 31
    src = struct.pack(f"<{len(raw)}I", *[n ^ flipped for n in raw])
    peaks = list(accumulate(raw, max, initial=5))[1:]
    out = struct.pack(f"<{len(raw)}I", *[n ^ flipped for n in peaks])
    args = (len(raw), 5, flipped)
    yield Frame("running_peak", (src,), bytes(len(src)), args, True, out, peaks[-1])
    yield Frame("running_peak", (src,), bytes(len(src) - 1), args, False, out[:-4] + bytes(3))
    yield Frame("running_peak", (src,), bytes(len(src)), (len(raw), full, flipped), False, bytes(len(src)))
    for name, k in (("bytes8", 8), ("halves4", 16), ("ints2", 32)):
        mask = (1 << k) - 1

        def fields(v):
            return [(v >> i) & mask for i in range(0, 64, k)]

        def pack(values, step=k):
            return sum((v & mask) << (i * step) for i, v in enumerate(values))

        for a, b in [(full, full), (0, full), (full, 1),
                     *((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(12))]:
            p, q = fields(a), fields(b)
            pairs = list(zip(p, q))
            words = [sum(abs(x-y) for x,y in pairs), sum(x*y for x,y in pairs) & full,
                     pack((x+y)//2 for x,y in pairs), pack((x+y+1)//2 for x,y in pairs),
                     pack(min(mask,x+y) for x,y in pairs), pack(max(0,x-y) for x,y in pairs),
                     pack(x+y-x*y for x,y in pairs), pack(min(x,y) << (b % k) for x,y in pairs),
                     pack(max(x,y) >> (a % k) for x,y in pairs), pack([b]*len(q)),
                     pack(p[:len(p)//2], 2*k), pack(q[len(q)//2:], 2*k), pack(p[::2]+q[::2])]
            out = b"".join(n.to_bytes(8, "little") for n in words)
            yield Frame(name, (), bytes(len(out)), (a,b), True, out)
        yield Frame(name, (), bytes(37), (a,b), False, out[:32] + bytes(5))


def fixture(_work):
    cases = [*word_frames(), *paired_frames(), *pitched_frames(), *field_frames()]
    return Fixture(HERE / "words.vive", cases, alternate=(cases, ("-DVV_LANES_PORTABLE",)))


if __name__ == "__main__":
    run(fixture)
