"""Independent QOI wire fixtures."""
from collections import Counter
from dataclasses import dataclass
import struct

MARKER = b"\0" * 7 + b"\1"

def packet(w, h, chunks=b"", channels=4, space=0):
    return struct.pack(">4sIIBB", b"qoif", w, h, channels, space) + chunks + MARKER


@dataclass
class Packet:
    data: bytes
    rgb: bytes
    opcodes: Counter
    space: int


def decode_packets(data, w, h):
    packets = []
    pos = 0
    while pos < len(data):
        start = pos
        magic, width, height, channels, space = struct.unpack_from(">4sIIBB", data, pos)
        assert (magic, width, height, channels) == (b"qoif", w, h, 3) and space in (0, 1), (start, w, h)
        pos += 14
        rgb, kinds = bytearray(), Counter()
        index = [(0, 0, 0, 0)] * 64
        r, g, b, a = 0, 0, 0, 255
        while len(rgb) < 3 * w * h:
            tag = data[pos]
            pos += 1
            repeat = 1
            if tag == 0xfe:
                kind = "rgb"
                r, g, b = data[pos:pos + 3]
                pos += 3
            elif tag == 0xff:
                kind = "rgba"
                r, g, b, a = data[pos:pos + 4]
                pos += 4
            elif tag < 0x40:
                kind = "index"
                r, g, b, a = index[tag]
            elif tag < 0x80:
                kind = "diff"
                r = (r + ((tag >> 4) & 3) - 2) & 255
                g = (g + ((tag >> 2) & 3) - 2) & 255
                b = (b + (tag & 3) - 2) & 255
            elif tag < 0xc0:
                kind = "luma"
                low = data[pos]
                pos += 1
                dg = (tag & 63) - 32
                r, g, b = (r + dg + (low >> 4) - 8) & 255, (g + dg) & 255, (b + dg + (low & 15) - 8) & 255
            else:
                kind = "run"
                repeat = (tag & 63) + 1
            assert a == 255, (start, pos, a)
            index[(3 * r + 5 * g + 7 * b + 11 * a) % 64] = r, g, b, a
            rgb.extend(bytes((r, g, b)) * repeat)
            kinds[kind] += 1
        assert len(rgb) == 3 * w * h and data[pos:pos + 8] == MARKER, (start, pos, len(rgb))
        pos += 8
        packets.append(Packet(data[start:pos], bytes(rgb), kinds, space))
    return packets
