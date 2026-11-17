"""Construct Original Sound Quality files from independent predictor and Rice rules."""
import math
import struct


def signed(x, bits=32):
    sign = 1 << (bits - 1)
    return ((x + sign) & (2 * sign - 1)) - sign


def trunc(x, divisor):
    return x // divisor if x >= 0 else -((-x) // divisor)


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.pos = 0

    def put(self, value, width):
        for i in range(width):
            if self.pos % 8 == 0:
                self.data.append(0)
            self.data[-1] |= ((value >> i) & 1) << (self.pos % 8)
            self.pos += 1

    def rice(self, value, k):
        quotient = value >> k
        if quotient > 512:
            raise ValueError((value, k))
        self.put(0, quotient)
        if quotient != 512:
            self.put(1, 1)
        self.put(value, k)


def prediction(kind, history, last):
    a, b, c, d, _ = history
    delta = trunc(last, 2)
    p2 = signed(2 * a - b)
    p3 = signed(3 * (a - b) + c)
    return (0, a, a + delta, p2, p2 + delta, p3, p3 + delta,
            trunc(signed(p2 + p3), 2) + delta, trunc(signed(p2 + p3), 2),
            trunc(signed(2 * p2 + p3), 3) + delta, trunc(signed(p2 + 2 * p3), 3) + delta,
            trunc(signed(a + b), 2), b, trunc(signed(d + b), 2), trunc(signed(p2 + a), 2) + delta)[kind]


def adaptive_k(recent, count):
    total = sum(recent)
    if total == 0:
        return 0
    whole = int(total / count)
    logarithm = max(0, (((whole - 1) << 1) & 0xffffffff).bit_length() - 1)
    return logarithm if logarithm < 30 else max(1, min(31, math.floor(total / 1.4426952 + .5)))


def wave_file(extra, coded, chunks=()):
    tag = lambda name, value: name + struct.pack("<I", len(value)) + value
    wave = b"WAVE" + tag(b"fmt ", bytes(16)) + b"".join(tag(n, d) for n, d in chunks) + tag(b"data", coded)
    return tag(b"OSQ ", extra) + tag(b"RIFF", wave)


def _stream(depth, channels, schedule, samples):
    history = [[0] * 5 for _ in range(channels)]
    old_decor = 0
    coded = bytearray()
    pcm = bytearray()
    total = samples * len(schedule) - 5
    for frame, (kind, mode, decor, shifted) in enumerate(schedule):
        n = min(samples, total - frame * samples)
        decor = int(channels == 2 and decor)
        bits = Bits()
        bits.put(0, 1)
        bits.put(decor, 1)
        bits.put(shifted, 1)
        params = []
        for ch in range(channels):
            pred = (kind + ch * 3) % 15
            coding = (mode + ch) % 4
            width = 7 if coding == 3 else 3
            params.append([pred, coding, width])
            bits.rice(pred, 5)
            bits.rice(coding, 3)
            if coding:
                bits.rice(width, 4)
        previous = [0] * channels
        recent = [[0, 0, 0] for _ in range(channels)]
        for row in range(n):
            values = []
            for ch, (pred, coding, width) in enumerate(params):
                hist = history[ch]
                if ch == 1 and old_decor != decor:
                    for j in range(4):
                        hist[j] = signed(hist[j] + (-1 if decor else 1) * history[0][j + 1])
                    old_decor = decor
                res = ((row * 11 + frame * 7 + ch * 13 + 1) % 55) - 27 if coding else 0
                if coding == 3:
                    bits.put(res, width)
                elif coding:
                    bits.rice(abs(res), width)
                    bits.put(int(res < 0), 1)
                x = signed(res + prediction(pred, hist, previous[ch]))
                previous[ch] = res
                if shifted:
                    x = signed(x * 256)
                hist[:] = [x, *hist[:4]]
                if coding == 2:
                    recent[ch][row % 3] = abs(x)
                    params[ch][2] = adaptive_k(recent[ch], row + 1)
                if ch and decor:
                    x = signed(x + values[0])
                if shifted:
                    hist[0] = trunc(hist[0], 256)
                values.append(x)
            for x in values:
                if depth == 8:
                    pcm.append(max(0, min(255, x + 128)))
                elif depth == 16:
                    pcm.extend(struct.pack("<h", signed(x, 16)))
                else:
                    pcm.extend(struct.pack("<i", signed(x * 256)))
        coded.extend(bits.data)
    extra = bytearray(48)
    extra[0], extra[2], extra[3] = 1, depth, channels
    struct.pack_into("<IH", extra, 4, 48000, samples)
    struct.pack_into("<Q", extra, 16, total)
    return wave_file(extra, coded, ((b"JUNK", b"odd"),)), bytes(pcm)


def authored(depth, channels, kind, mode, samples=19, frames=3):
    schedule = [((kind + i * 5) % 15, (mode + i) % 4, i % 2, i == 2) for i in range(frames)]
    return _stream(depth, channels, schedule, samples)


def predictor_corpus(depth, channels, samples=19):
    schedule = [(kind, mode, (kind + mode + variation) % 2, variation == 2)
                for variation in range(3) for kind in range(15) for mode in range(4)]
    return _stream(depth, channels, schedule, samples)
