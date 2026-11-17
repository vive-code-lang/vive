"""AVC parameter-set RBSPs for fields rarely present in conformance movies."""
class Bits:
    def __init__(self, nal):
        self.data = f"{0x60 | nal:08b}"

    def put(self, width, value):
        self.data += format(value, f"0{width}b")

    def flag(self, *values):
        self.data += "".join("1" if v else "0" for v in values)

    def ue(self, *values):
        for value in values:
            digits = f"{value + 1:b}"
            self.data += "0" * (len(digits) - 1) + digits

    def se(self, *values):
        self.ue(*(2 * abs(v) - (v > 0) for v in values))

    def finish(self):
        data = self.data + "1"
        data += "0" * (-len(data) % 8)
        return int(data, 2).to_bytes(len(data) // 8, "big")


def scaling(b, count):
    for i in range(count):
        b.flag(i in (0, 6, count - 1))
        if i == 0:
            b.se(*([0] * 16))
        elif i in (6, count - 1):
            b.se(3, -11)


def hrd(b):
    b.ue(1)
    b.put(8, 0x7b)
    for rate in (0, 65537):
        b.ue(rate, rate + 1)
        b.flag(rate)
    for length in (2, 23, 5, 18):
        b.put(5, length)


def vui(b, detail):
    b.flag(detail)
    if detail:
        b.put(8, 255)
        b.put(16, 5)
        b.put(16, 7)
    b.flag(detail)
    if detail:
        b.flag(1)
    b.flag(detail)
    if detail:
        b.put(3, 3)
        b.flag(1, detail == 2)
        if detail == 2:
            for value in (1, 9, 10):
                b.put(8, value)
    b.flag(detail)
    if detail:
        b.ue(0, 5)
    b.flag(detail)
    if detail:
        b.put(32, 1001)
        b.put(32, 60000)
        b.flag(detail == 2)
    for present in (detail == 2, detail == 2):
        b.flag(present)
        if present:
            hrd(b)
    if detail == 2:
        b.flag(1)
    b.flag(detail, detail == 2)
    if detail == 2:
        b.flag(1)
        b.ue(0, 16, 16, 14, 6, 9)


def sps(profile, poc, detail, width=15, height=7):
    b = Bits(7)
    b.put(8, profile)
    b.put(8, 0x10)
    b.put(8, 31)
    b.ue(0)
    if profile in (44, 100, 244):
        b.ue(3)
        b.flag(0)
        b.ue(2, 2)
        b.flag(1, 1)
        scaling(b, 12)
    b.ue(1, poc)
    if poc == 0:
        b.ue(3)
    elif poc == 1:
        b.flag(1)
        b.se(-17, 3)
        b.ue(3)
        b.se(0, -2, 5)
    b.ue(3)
    b.flag(0)
    b.ue(width, height)
    b.flag(0, 1, 1, 1)
    b.ue(0, 1, 3, 0)
    b.flag(detail >= 0)
    if detail >= 0:
        vui(b, detail)
    return b.finish()


def extension(aux):
    b = Bits(13)
    b.ue(0, aux)
    if aux:
        b.ue(4)
        b.flag(0)
        b.put(13, 6000)
        b.put(13, 7)
    b.flag(0)
    return b.finish()


def pps(map_type, more, pic_size=128):
    b = Bits(8)
    b.ue(2, 0)
    b.flag(1, 1)
    last = 2 if map_type >= 0 else 0
    b.ue(last)
    if last:
        b.ue(map_type)
        if map_type == 0:
            b.ue(0, 23, pic_size - 1)
        elif map_type == 2:
            b.ue(3, 9, 11, pic_size - 1)
        elif map_type in (3, 4, 5):
            b.flag(1)
            b.ue(10)
        elif map_type == 6:
            b.ue(pic_size - 1)
            for i in range(pic_size):
                b.put(2, i % (last + 1))
    b.ue(1, 1)
    b.flag(0)
    b.put(2, 1)
    b.se(-4, 2, -8)
    b.flag(1, 0, 1)
    if more:
        b.flag(1, 1)
        scaling(b, 12)
        b.se(9)
    return b.finish()


def records():
    values = [(7, 3, sps(profile, poc, detail), 0)
              for profile in (44, 66, 100, 183, 244)
              for poc in range(3) for detail in (-1, 0, 1, 2)]
    values.extend((13, 3, extension(i), 0) for i in range(4))
    values.append((7, 1, sps(100, 0, 1), 0))
    values.extend((8, 3, pps(kind, more), 0) for kind in range(-1, 7) for more in (False, True))
    for kind, data in ((7, sps(100, 1, 2)), (13, extension(2)), (8, pps(6, True))):
        for stop in range(len(data)):
            values.append((kind, 0, data[:stop], 0))
        for i in range(len(data)):
            changed = data[:i] + bytes([data[i] ^ 0x88]) + data[i+1:]
            values.append((kind, 0, changed, 0))
    values.extend(((0, 0, b"", 0), (8, 0, pps(1, False), 0),
                   (7, 1, sps(100, 0, 0, width=99, height=99), 0),
                   (8, 0, pps(6, False, pic_size=10000), 6500)))
    return values
