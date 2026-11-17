"""Author DST packets from known, interleaved, MSB-first raw DSD."""
from dataclasses import dataclass
import random

FIR = ((-8,), (-16, 8), (-9, -5, 6))
PROB = ((-8,), (-16, 8), (-24, 24, -8))


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.n = 0

    def write(self, value, width=1):
        for bit in reversed(range(width)):
            if not self.n % 8:
                self.data.append(0)
            self.data[-1] |= (value >> bit & 1) << (7 - self.n % 8)
            self.n += 1

    def signed_rice(self, value, k):
        magnitude = abs(value)
        self.write(0, magnitude >> k)
        self.write(1)
        self.write(magnitude, k)
        if magnitude:
            self.write(value < 0)


def write_map(out, mapping):
    shared = all(i == 0 for i in mapping)
    out.write(shared)
    if not shared:
        books = 1
        for index in mapping[1:]:
            out.write(index, books.bit_length())
            books += index == books


def write_table(out, rows, methods, probability):
    width = 7 if probability else 9
    predictors = PROB if probability else FIR
    for row, method in zip(rows, methods):
        out.write(len(row) - 1, 6 if probability else 7)
        out.write(method is not None)
        seed = len(row)
        if method is not None:
            out.write(method, 2)
            seed = method + 1
        for value in row[:seed]:
            out.write(value - int(probability), width)
        if method is None:
            continue
        k = 4
        out.write(k, 3)
        for i in range(seed, len(row)):
            prediction = sum(t * row[i - j - 1] for j, t in enumerate(predictors[method]))
            out.signed_rice(row[i] + (prediction + 4) // 8, k)


def header(fmap, pmap, filters, probabilities, half, fm, pm):
    out = Bits()
    out.write(15, 4)  # One complete segment shared by all channels.
    out.write(pmap == fmap)
    write_map(out, fmap)
    if pmap != fmap:
        write_map(out, pmap)
    for flag in half:
        out.write(flag)
    write_table(out, filters, fm, False)
    write_table(out, probabilities, pm, True)
    return out


def compressed(raw, fmap, pmap, filters, probabilities, half, fm, pm):
    out = header(fmap, pmap, filters, probabilities, half, fm, pm)
    out.write(0)
    width = 4095
    transitions = []

    def emit(bit, probability):
        nonlocal width
        split = ((width >> 8) | ((width >> 7) & 1)) * probability
        lower = 0 if bit else width - split
        size = width - split if bit else split
        count = max(0, 12 - size.bit_length())
        transitions.append((lower, count))
        width = size << count

    first = filters[0][0] & 127
    emit(0, int(f"{first:07b}"[::-1], 2) + 1)
    channels = len(fmap)
    history = [int.from_bytes(b"\xaa" * 16, "little")] * channels
    for i in range(8 * len(raw) // channels):
        for ch, (f, p) in enumerate(zip(fmap, pmap)):
            bit = (raw[(i // 8) * channels + ch] >> (7 - i % 8)) & 1
            taps = filters[f]
            state = history[ch]
            dot = sum(t * (1 if (state >> j) & 1 else -1) for j, t in enumerate(taps))
            dot = (dot + 32768) % 65536 - 32768
            row = probabilities[p]
            prob = 128 if half[ch] and i < len(taps) else row[min(abs(dot) >> 3, len(row) - 1)]
            emit(bit ^ int(dot < 0), prob)
            history[ch] = ((state << 1) | bit) & ((1 << 128) - 1)

    # Choose a final code in its interval, then recover the initial code
    # and each step's refill bits by undoing that step's renormalization.
    code = 0
    refill = []
    for lower, count in reversed(transitions):
        refill.append((code, count))
        code = lower + (code >> count)
    out.write(code, 12)
    for value, count in reversed(refill):
        out.write(value, count)
    return bytes(out.data)


@dataclass
class Case:
    name: str
    channels: int
    rate: int
    packets: tuple
    reference: tuple | None = None
    fill: int = 0
    fail_at: int = 0
    diagnostic: str | None = None


def cases():
    for ch in range(1, 7):
        rate = 44100 if ch == 1 else 11025
        n = 588 * (rate * 8 // 44100) // 8
        raw = random.Random(500 + ch).randbytes(n * ch)
        fmap = list(range(ch))
        pmap = [0] * ch if ch % 2 == 0 else fmap
        orders = (1, 8, 9, 24, 65, 128)
        filters = [[((j * 19 + 3 * i) % 39) - 19 for j in range(orders[i])] for i in range(ch)]
        probabilities = [[1 + ((37 * j + 13 * i) % 128) for j in range(7 + 5 * i)]
                         for i in range(max(pmap) + 1)]
        fm = [None if i == 0 else (i - 1) % 3 for i in range(ch)]
        pm = [(i + 2) % 3 for i in range(len(probabilities))]
        half = [i % 2 for i in range(ch)]
        packet = compressed(raw, fmap, pmap, filters, probabilities, half, fm, pm)
        yield Case(f"coded-{ch}", ch, rate, (packet, packet, "flush", packet),
                   (raw, raw, "flush", raw))
        if ch == 2:
            yield Case("allocation-recovery", ch, rate, (packet,) * 3, (raw,) * 3, fail_at=2)
    # Method zero codes first differences. With k=4 these two series
    # include 1-, 24-, 25-, 52-, 69- and 103-zero unary prefixes.
    filters = [[-8, 9, 409, 793, -39, 1073, -575, 17, 0], [3, -1], [-31, 19, 2, -18, 3]]
    probabilities = [[1, 128, 8, 127], [128, 3, 119, 2, 64], [37, 21, 1, 128, 16]]
    fmap, pmap = [0, 1, 0, 2, 1, 2], [0, 0, 1, 1, 2, 0]
    raw = random.Random(844).randbytes(147 * 6)
    packet = compressed(raw, fmap, pmap, filters, probabilities, [1, 0, 1, 1, 0, 0],
                        [0, None, 2], [None, 0, 1])
    yield Case("crossed-maps-long-rice", 6, 11025, (packet, packet), (raw, raw),
               diagnostic="Not Same Mapping")
    for ch in (1, 2, 6):
        for fill in (0, 165):
            n = 147 * ch
            source = random.Random(ch + fill).randbytes(n + 19)
            packets, reference = [], []
            for count in (1, n // 3, n - 1, n, n + 19):
                payload = source[:count]
                packets.append(bytes([0x40]) + payload)
                initialized = payload[:n].ljust(n * 4, bytes([fill]))
                reference.append(initialized[::4])
            yield Case(f"raw-{ch}-{fill}", ch, 11025, tuple(packets), tuple(reference), fill=fill)
    raw = bytes([105]) * 147
    good = compressed(raw, [0], [0], [[0]], [[128]], [0], [None], [None])
    for label, payload, diagnostic in (
            ("short", b"\x80", None), ("reserved-raw", b"\x01\xa5", None),
            ("segmentation", b"\x80\0", "Not Same Segmentation"),
            ("channel-segmentation", b"\xc0\0", "Not Same Segmentation For All Channels"),
            ("segment-end", b"\xe0\0", "Not End Of Channel Segmentation")):
        yield Case(label, 1, 11025, (good, payload, good), diagnostic=diagnostic)
    for label, filters, probabilities in (("filter-overflow", [[0, 32768]], [[64]]),
                                        ("probability-overflow", [[0]], [[64, 136]])):
        out = header([0], [0], filters, probabilities, [1],
                     [0 if len(filters[0]) > 1 else None], [0 if len(probabilities[0]) > 1 else None])
        out.write(0, 13)
        yield Case(label, 1, 11025, (good, bytes(out.data), good))
    out = header([0], [0], [[2]], [[64]], [0], [None], [None])
    out.write(1)
    yield Case("arithmetic-reserved", 1, 11025, (good, bytes(out.data), good))
    invalid = Bits()
    for val, width in ((15, 4), (1, 1), (0, 1), (1, 1), (3, 2)):
        invalid.write(val, width)
    yield Case("undefined-channel-map", 3, 11025, (bytes(invalid.data),))
    for kind in ("filter", "probability"):
        invalid = Bits()
        invalid.write(0b1111110, 7)  # common segment, common map, one model, no half probability
        if kind == "probability":
            write_table(invalid, [[0]], [None], False)
        invalid.write(0, 7 if kind == "filter" else 6)
        invalid.write(1)
        invalid.write(3, 2)
        yield Case(f"reserved-{kind}-predictor", 1, 11025, (good, bytes(invalid.data), good))
    yield Case("seven-channels", 7, 11025, (), diagnostic="Channel count 7")
    yield Case("sample-rate-fraction", 1, 8000, ())
    yield Case("sample-rate-range", 1, 512 * 44100 + 1, ())
