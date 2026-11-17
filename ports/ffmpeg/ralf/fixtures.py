"""Construct RALF packets from the pinned length codebooks and known PCM."""
from dataclasses import dataclass
from functools import cache
import re
import struct


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.length = 0

    def put(self, value, width):
        for shift in reversed(range(width)):
            offset = self.length % 8
            if not offset:
                self.data.append(0)
            self.data[-1] |= ((value >> shift) & 1) << (7 - offset)
            self.length += 1

    def ue(self, value):
        width = (value + 1).bit_length()
        self.put(0, width - 1)
        self.put(value + 1, width)


class Codebooks:
    """The release stores two canonical Huffman lengths (minus one) per byte."""

    def __init__(self, source):
        self.rows = {}
        self.count = dict(filter_param=643, bias=255, coding_mode=140,
                          filter_coeffs=43, short_codes=169, long_codes=441)
        header = (source / "libavcodec/ralfdata.h").read_text()
        for name in self.count:
            body = re.search(r"\b" + name + r"_def\[[^=]+=\s*\{(.*?)\n\};", header, re.S)[1]
            self.rows[name] = [bytes.fromhex("".join(re.findall(r"0x([a-fA-F0-9]{2})", row)))
                               for row in re.findall(r"\{([^{}]+)\}", body)]

    @cache
    def words(self, name, row):
        values = self.rows[name][row]
        lengths = [(values[i // 2] >> (4 if i % 2 == 0 else 0) & 15) + 1
                   for i in range(self.count[name])]
        result = [None] * len(lengths)
        code = previous = 0
        for length, symbol in sorted((v, i) for i, v in enumerate(lengths)):
            code <<= length - previous
            result[symbol] = (code, length)
            code, previous = code + 1, length
        return result

    def put(self, bits, name, row, symbol):
        bits.put(*self.words(name, row)[symbol])


def extended(value, span):
    if value <= -span:
        return 0, -span - value
    if value >= span:
        return span * 2, value - span
    return value + span, None


def field(bits, books, name, row, value, span, low_bits):
    symbol, tail = extended(value >> low_bits, span)
    books.put(bits, name, row, symbol)
    if tail is not None:
        bits.ue(tail)
    bits.put(value, low_bits)


def channel(bits, books, samples, mode, width, coding, bias, predictor):
    if coding == "raw":
        books.put(bits, "filter_param", mode, 642)
        for sample in samples:
            bits.put(sample, width)
        return
    precision, taps = predictor
    param = 0 if coding == "constant" else 1 + 64 * precision + len(taps)
    books.put(bits, "filter_param", mode, param)
    field(bits, books, "bias", mode, samples[0] if coding == "constant" else bias, 127, 4)
    if coding == "constant":
        assert all(x == samples[0] for x in samples)
        return
    previous = context = 0
    for tap in taps:
        coefficient = tap << precision
        baseline = previous - (12 << precision) if not context else previous
        row = (mode * 10 + precision) * 11 + context + 5
        field(bits, books, "filter_coeffs", row, coefficient + baseline, 21, precision)
        previous = coefficient
        scaled = coefficient >> precision
        context = min(abs(scaled).bit_length(), 5) * (-1 if scaled < 0 else 1)
    books.put(bits, "coding_mode", mode, coding)
    values = [sample - bias for sample in samples]
    residuals = []
    for i, value in enumerate(values):
        total = sum(c * values[i - j - 1] for j, c in enumerate(taps[:i]))
        predicted = ((abs(total) + 4) // 8) * (-1 if total < 0 else 1)
        residuals.append(value - max(-(1 << width), min((1 << width) - 1, predicted)))
    low = min(max((coding // 5 - 3) // 2, 0), 10)
    if low == 10 and coding % 5 != 2:
        low -= 1
    span, table, row = ((6, "short_codes", mode * 15 + coding) if coding < 15 else
                        (10, "long_codes", mode * 125 + coding - 15))
    for a, b in zip(residuals[::2], residuals[1::2]):
        x, tail_x = extended(a >> low, span)
        y, tail_y = extended(b >> low, span)
        books.put(bits, table, row, x * (2 * span + 1) + y)
        for tail in (tail_x, tail_y):
            if tail is not None:
                bits.ue(tail)
        bits.put(a, low)
        bits.put(b, low)


def block(books, size, stereo=0, coding=0, predictor=(0, ())):
    bits = Bits()
    exponent = size.bit_length() - 1
    unary = 12 - (exponent ^ 1 if exponent <= 7 else exponent)
    bits.put(-1, unary)
    if unary < 6:
        bits.put(0, 1)
    if stereo:
        bits.put(stereo - 1, 2)
    if coding == "constant":
        left, right = [2079] * size, [-3217] * size
    elif coding == "raw":
        left = [((i * 293 + i // 5 * 13) % 65536) - 32768 for i in range(size)]
        right = [((i * 197 + i // 7 * 17) % 65536) - 32768 for i in range(size)]
    else:
        # The escape suffix uses get_ue_golomb's 0..8190 domain, including
        # on a stereo difference that is itself predicted from its predecessor.
        left = [((i * 293 + i // 5 * 13) % 2141) - 1070 for i in range(size)]
        right = [((i * 197 + i // 7 * 17) % 3191) - 1595 for i in range(size)]
    side = [a - b for a, b in zip(left, right)]
    first = (right if stereo == 3 else [(a + b) // 2 for a, b in zip(left, right)]
             if stereo == 4 else left)
    channel(bits, books, first, int(stereo == 4), 16, coding, -47, predictor)
    if stereo:
        channel(bits, books, right if stereo == 1 else side, 0 if stereo == 1 else 2,
                16 if stereo == 1 else 17, coding, 91, predictor)
    return bytes(bits.data), (left, right) if stereo else (left,)


def packet(blocks, sizes=None):
    table = Bits()
    for i, (wire, planes) in enumerate(blocks):
        table.put(len(wire) if sizes is None else sizes[i], 13 + len(planes))
        table.put(i & 1, 1)
        if i & 1:
            table.put(317, 9)
    return struct.pack(">H", table.length) + table.data + b"".join(b[0] for b in blocks)


def pcm(*blocks):
    return b"".join(struct.pack(f"<{len(samples)}h", *samples)
                    for parts in zip(*(b[1] for b in blocks)) for samples in parts)


def extra(channels=1, rate=44100, maximum=4096, version=0x103):
    return struct.pack(">4sHHHHIII", b"LSD:", version, 0, channels, 0, rate, maximum, 0)


@dataclass
class Case:
    name: str
    extra: bytes
    packets: tuple = ()
    frames: tuple = ()
    opens: bool = True


def cases(source):
    books = Codebooks(source)
    for channels, rate, high, ver, ok in [(1, 8000, 1, 0x103, True), (2, 96000, 1 << 20, 0x103, True),
            (1, 44100, 0xffffffff, 0x103, True), (0, 8000, 4096, 0x103, False),
            (3, 44100, 4096, 0x103, False), (1, 7999, 4096, 0x103, False),
            (1, 96001, 4096, 0x103, False), (1, 8000, 0, 0x103, False),
            (1, 8000, (1 << 20) + 1, 0x103, False), (2, 8000, 4, 0x104, False)]:
        yield Case(f"open-{channels}-{rate}-{high}-{ver}", extra(channels, rate, high, ver), opens=ok)
    yield Case("short-extradata", extra()[:23], opens=False)
    yield Case("signature", b"FAKE" + extra()[4:], opens=False)
    for dmode in range(5):
        blocks = [block(books, 64, dmode, "constant"), block(books, 128, dmode, "raw"),
                  block(books, 256, dmode, 0), block(books, 64, dmode, 14, (0, (8,))),
                  block(books, 64, dmode, 15, (2, (-8, 0, 0, 0, 0))), block(books, 128, dmode, 137),
                  block(books, 128, dmode, 139, (9, (8,) + (0,) * 63))]
        # Each public packet produces a frame; the table also groups unlike
        # blocks into a single frame with independent per-block PTS flags.
        units = [*[(b,) for b in blocks], tuple(blocks[:4])]
        yield Case(f"channel-mode-{dmode}", extra(2 if dmode else 1),
                   tuple(packet(unit) for unit in units), tuple(pcm(*unit) for unit in units))
    # Mono selects codebook set 0 and mid/side selects sets 1 and 2.
    # The tap sequence visits all eleven signed magnitude contexts.
    taps = (1, 2, 4, 8, 16, -1, -2, -4, -8, -16, 0, 1)
    for mode in (0, 4):
        blocks = [block(books, 64, mode, coding) for coding in range(140)]
        blocks += [block(books, 64, mode, 137, (precision, taps)) for precision in range(10)]
        groups = [blocks[i:i + 10] for i in range(0, len(blocks), 10)]
        yield Case(f"codebooks-{mode}", extra(2 if mode else 1),
                   tuple(map(packet, groups)), tuple(pcm(*g) for g in groups))
    sizes = [block(books, n, coding="constant") for n in (64, 128, 256, 512, 1024, 2048, 4096)]
    yield Case("block-lengths", extra(), (packet(sizes),), (pcm(*sizes),))
    small, large = sizes[0], sizes[-1]
    good = packet([small])
    yield Case("partial-frame", extra(), (packet([small, small], [len(small[0]), 800]), good),
               (pcm(small), pcm(small)))
    truncated = (block(books, 64, coding="raw")[0][:4], small[1])
    yield Case("truncated-samples", extra(), (packet([small, truncated]), good), (pcm(small), pcm(small)))
    yield Case("sample-limit", extra(rate=8000), (packet([large, large]), good), (pcm(large), pcm(small)))
    yield Case("bad-tables", extra(), (b"1234", b"\xff\xffabc", b"\xf0\x01" + bytes(7683), good),
               (pcm(small),))
    # In raw stereo the first 8,192-byte receive fragment ends inside the
    # second channel. The next AVPacket repeats the table before its tail.
    big = block(books, 2048, 1, "raw")
    encoded = packet([big])
    head, tail = encoded[:8192], encoded[:4] + encoded[8192:]
    assert len(head) == 8192 and 4 < len(tail) < 8192
    normal = block(books, 64, 2, 3)
    after = packet([normal])
    yield Case("split-and-unsplit", extra(2), (head, tail, encoded, after), (pcm(big), pcm(big), pcm(normal)))
    yield Case("flush-between-fragments", extra(2), (head, "flush", after, "drain", "flush", head, tail),
               (pcm(normal), pcm(big)))
    yield Case("orphan-tail-after-flush", extra(2), (head, "flush", tail, after), (pcm(normal),))
    yield Case("invalid-continuations", extra(2),
               (head, tail[:2] + bytes([tail[2] ^ 1]) + tail[3:], head, b"\x00", head, tail[:4],
                head, tail + bytes(8193 - len(tail)), after), (pcm(normal),))
    yield Case("drain-first-fragment", extra(2), (head, "drain"), ())
