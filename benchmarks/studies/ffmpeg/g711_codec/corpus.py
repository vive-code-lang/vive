"""Generate the original full-domain G.711 corpora and independent wire-code expectations."""
from bisect import bisect_right
import struct

FRAMES = 327680
PACKETS = (160, 4096)
DIRECTIONS = ("encode", "decode")
LAWS = ("mulaw", "alaw")
CASES = [(direction, law, packet) for direction in DIRECTIONS for law in LAWS for packet in PACKETS]


def expand(law, code):
    if law == "alaw":
        value = code ^ 0x55
        segment = (value >> 4) & 7
        level = (value & 15) * 16 + 8
        magnitude = (level + 256) << (segment - 1) if segment else level
        return magnitude if value & 128 else -magnitude
    value = code ^ 255
    magnitude = (((value & 15) * 8 + 132) << ((value >> 4) & 7)) - 132
    return -magnitude if value & 128 else magnitude


def inputs(directory):
    directory.mkdir(parents=True, exist_ok=True)
    words = [(i * 40503 + 17) & 65535 for i in range(65536)]
    codes = bytes((i * 181 + 17) & 255 for i in range(256))
    data = {"s16le": struct.pack("<65536H", *words) * (FRAMES // len(words))}
    data.update({law: codes * (FRAMES // len(codes)) for law in LAWS})
    for kind, contents in data.items():
        (directory / (kind + ".input")).write_bytes(contents)
    expected = {}
    for law in LAWS:
        mask = 255 if law == "mulaw" else 213
        levels = [expand(law, index ^ mask) for index in range(128)]
        boundaries = [(a + b + 4) // 8 for a, b in zip(levels, levels[1:])]
        period = bytearray()
        for word in words:
            signed = word if word < 32768 else word - 65536
            quarter = signed // 4
            index = bisect_right(boundaries, abs(quarter))
            period.append(index ^ mask ^ (128 if quarter < 0 else 0))
        expected["encode", law] = bytes(period) * (FRAMES // len(words))
        expected["decode", law] = struct.pack("<256h", *(expand(law, code) for code in codes)) * (FRAMES // len(codes))
    return expected
