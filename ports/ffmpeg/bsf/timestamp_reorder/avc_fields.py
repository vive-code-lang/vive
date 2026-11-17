"""Construct H.264 I_PCM pictures with explicit type-1/type-2 POC and MMCO 5."""
import struct


class Bits:
    def __init__(self):
        self.value = ""

    def put(self, n, width):
        self.value += format(n, f"0{width}b")

    def ue(self, n):
        code = f"{n + 1:b}"
        self.value += "0" * (len(code) - 1) + code

    def se(self, n):
        self.ue(2 * abs(n) - (n > 0))

    def align(self):
        self.value += "0" * (-len(self.value) % 8)

    def nal(self, header):
        self.put(1, 1)
        self.align()
        rbsp = int(self.value, 2).to_bytes(len(self.value) // 8, "big")
        out = bytearray([0, 0, 0, 1, header])
        zeros = 0
        for b in rbsp:
            if zeros == 2 and b <= 3:
                out.append(3)
                zeros = 0
            out.append(b)
            zeros = zeros + 1 if b == 0 else 0
        return bytes(out)


def parameter_sets(kind, fields):
    b = Bits()
    b.put(66, 8)
    b.put(0, 8)
    b.put(10, 8)
    b.ue(0)  # SPS id
    b.ue(0)  # 4-bit frame_num
    b.ue(kind)
    if kind == 1:
        b.put(0, 1)
        b.se(-1)
        b.se(1)
        b.ue(2)
        b.se(1)
        b.se(3)
    b.ue(2)  # max references
    b.put(0, 1)
    b.ue(0)
    b.ue(0)  # one macroblock per field or frame
    b.put(int(not fields), 1)
    if fields:
        b.put(0, 1)
    b.put(1, 1)
    b.put(0, 2)
    sps = b.nal(0x67)
    b = Bits()
    b.ue(0)
    b.ue(0)
    b.put(0, 1)
    b.put(1, 1)  # bottom-field POC is present in a frame
    for _ in range(3):
        b.ue(0)
    b.put(0, 3)
    for _ in range(3):
        b.se(0)
    b.put(0, 3)
    return sps + b.nal(0x68)


def picture(kind, fields, i, number, bottom, ref, delta, reset):
    idr = i < (2 if fields else 1)
    b = Bits()
    b.ue(0)
    b.ue(2)  # I slice
    b.ue(0)
    b.put(number, 4)
    if fields:
        b.put(1, 1)
        b.put(bottom, 1)
    if idr:
        b.ue(0)
    if kind == 1:
        b.se(delta)
        if not fields:
            b.se(-1 if i % 3 == 1 else 0)
    if ref:
        if idr:
            b.put(0, 2)
        else:
            b.put(reset, 1)
            if reset:
                b.ue(5)
                b.ue(0)
    b.se(0)
    b.ue(25)  # I_PCM
    b.align()
    b.value += f"{32 + i:b}".zfill(8) * 256 + "10000000" * 128
    return b.nal(0x65 if idr else (0x61 if ref else 0x01))


def write_fixture(path, kind, fields):
    # Reference frames advance frame_num; non-reference pictures reuse its
    # next value. MMCO 5 restarts numbering within the same sequence.
    numbers = (0, 1, 2, 2, 3, 1, 2, 2)
    refs = (1, 1, 0, 1, 1, 1, 0, 1)
    deltas = (0, 0, -3, 0, 1, 0, -2, 0)
    if fields:
        numbers = (0, 0, 1, 1, 2, 2, 3, 3)
        refs = (1,) * 8
        deltas = (0,) * 8
    packets = []
    for i, (number, ref, delta) in enumerate(zip(numbers, refs, deltas)):
        au = picture(kind, fields, i, number, i % 2, ref, delta, int(i == 4 and not fields))
        if not i:
            au = parameter_sets(kind, fields) + au
        packets.append(au)
    with path.open("wb") as out:
        out.write(struct.pack("<I", len(packets)))
        for i, packet in enumerate(packets):
            out.write(struct.pack("<iiI", i, i, len(packet)))
            out.write(packet)
    return packets
