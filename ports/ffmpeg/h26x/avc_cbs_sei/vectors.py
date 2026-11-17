"""Bit-exact payloads for the seven registered H.264 SEI descriptor callbacks."""
import struct
from h26x.avc_cbs_parameters.vectors import Bits


class Payload(Bits):
    def __init__(self):
        self.data = ""

    def signed(self, width, value):
        if width:
            self.put(width, value & ((1 << width) - 1))


def buffering(id, hrd, invalid=False):
    b = Payload()
    b.ue(id)
    for enabled, count, width in ((hrd & 1, 2, 5), (hrd & 2, 3, 9)):
        if enabled:
            for i in range(count):
                b.put(width, 0 if invalid else i + 3)
                b.put(width, ((1 << width) - 1) - i)
    return b.data


def timing(hrd, offset, picture, variant):
    b = Payload()
    if hrd & 1:
        b.put(5, 21)
        b.put(6, 44)
    elif hrd & 2:
        b.put(8, 180)
        b.put(3, 6)
    if hrd & 4:
        return b.data
    b.put(4, picture)
    if picture > 8:
        return b.data
    for i in range((1, 1, 1, 2, 2, 3, 3, 2, 3)[picture]):
        enabled = variant != 3 or i != 0
        b.flag(enabled)
        if not enabled:
            continue
        b.put(2, i % 3)
        b.flag(i & 1)
        b.put(5, 5)
        full = i == 0 and variant != 3
        b.flag(full, 0, 1)
        b.put(8, 199)
        if full:
            b.put(6, 59)
            b.put(6, 28)
            b.put(5, 23)
        else:
            seconds = variant != 0
            b.flag(seconds)
            if seconds:
                b.put(6, 32)
                minutes = variant != 1
                b.flag(minutes)
                if minutes:
                    b.put(6, 18)
                    b.flag(variant == 3)
                    if variant == 3:
                        b.put(5, 15)
        width = offset if hrd & 3 else 24
        b.signed(width, -1 if width <= 2 else -3)
    return b.data


def pan(cancel):
    b = Payload()
    b.ue(712)
    b.flag(cancel)
    if not cancel:
        b.ue(2)
        for i in range(3):
            b.se(-1701 - i, i, 109, -3)
        b.ue(1400)
    return b.data


def recovery(invalid=False):
    b = Payload()
    b.ue(65000)
    b.flag(1, 0)
    b.put(2, 3 if invalid else 2)
    return b.data


def grain(cancel=False, explicit=False, signed=False, invalid=False):
    b = Payload()
    b.flag(cancel)
    if cancel:
        return b.data
    b.put(2, int(signed))
    b.flag(explicit)
    if explicit:
        b.put(3, 4)
        b.put(3, 3)
        b.flag(1)
        b.put(8, 9)
        b.put(8, 16)
        b.put(8, 9)
    b.put(2, 1)
    b.put(4, 12)
    b.flag(1, 0, 1)
    for c in (0, 2):
        b.put(8, 2)
        b.put(3, 5 if c == 2 else 3)
        for i in range(3):
            b.put(8, 20 * i)
            b.put(8, 20 * i + 19)
            for j in range(6 if c == 2 else 4):
                value = 9 + 3*i + j
                b.se(-100000 if invalid else -value if signed and j % 2 else value)
    b.ue(1000)
    return b.data


def packing(cancel, quincunx, kind):
    b = Payload()
    b.ue(7)
    b.flag(cancel)
    if not cancel:
        b.put(7, kind)
        b.flag(quincunx)
        b.put(6, 2)
        b.flag(1, 0, 1, 1, 0, 1)
        if not quincunx and kind != 5:
            for pos in (0, 15, 5, 1):
                b.put(4, pos)
        b.put(8, 0)
        b.ue(1200)
    b.flag(1)
    return b.data


def orientation(cancel):
    b = Payload()
    b.flag(cancel)
    if not cancel:
        b.flag(1, 0)
        b.put(16, 49152)
        b.ue(12000)
        b.flag(1)
    return b.data


def records():
    # Registry 0 is empty, 1 contains only SPS 3, 2 has two inactive sets
    # and 3 has SPS 13 active. HRD bits 0/1 select NAL/VCL, bit 2 omits clocks.
    originals = []
    def add(kind, registry, hrd, off, data, valid=True):
        originals.append((kind, registry, hrd, off, data, 5 if valid else 2))
    for registry in range(4):
        for hrd in range(4):
            for id in (3, 13, 17):
                add(0, registry, hrd, 3, buffering(id, hrd), (id == 3 and registry > 0) or (id == 13 and registry >= 2))
            add(0, registry, hrd, 3, buffering(3, hrd, True), registry != 0 and hrd == 0)
            for picture in range(9):
                off = (0, 1, 3, 11, 24, 31)[picture % 6]
                add(1, registry, hrd, off, timing(hrd, off, picture, picture % 4), registry in (1, 3))
        add(1, registry, 5, 3, timing(5, 3, 0, 0), registry in (1, 3))
        add(1, registry, 1, 1, timing(1, 1, 9, 0), False)
        for explicit in (False, True):
            for signed in (False, True):
                add(19, registry, 0, 0, grain(explicit=explicit, signed=signed), explicit or registry in (1, 3))
        add(19, registry, 0, 0, grain(cancel=True))
    add(19, 1, 0, 0, grain(explicit=True, invalid=True), False)
    for cancel in (False, True):
        add(2, 0, 0, 0, pan(cancel))
        add(47, 0, 0, 0, orientation(cancel))
        for quincunx in (False, True):
            for kind in (0, 5, 7):
                add(45, 0, 0, 0, packing(cancel, quincunx, kind))
    add(6, 0, 0, 0, recovery())
    add(6, 0, 0, 0, recovery(True), False)
    damaged = []
    for kind in (0, 1, 2, 6, 19, 45, 47):
        k, reg, flags, offset, data, _ = max((x for x in originals if x[0] == kind and x[-1] == 5), key=lambda x: len(x[4]))
        for n in range(0, len(data)):
            damaged.append((k, reg, flags, offset, data[:n], 0))
    cases = originals + damaged
    chunks = []
    for i, (kind, registry, hrd, offset, data, expected) in enumerate(cases):
        leading = (0, 1, 5)[i % 3]
        bits = '0' * leading + data
        raw = bits + '0' * (-len(bits) % 8)
        binary = int(raw or '0', 2).to_bytes(len(raw) // 8, 'big')
        chunks.extend((struct.pack(">6B", kind, registry, hrd, offset, leading, expected),
                       len(bits).to_bytes(3, 'big'), binary))
    return b''.join(chunks), len(cases)
