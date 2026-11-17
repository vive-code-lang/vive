"""Slice syntax histories that exercise field conditions and partial state."""
from h26x.avc_cbs.check import event
from h26x.avc_cbs_parameters.vectors import Bits


def parameters(v):
    # Use a non-default colour configuration, fields, POC and reference counts.
    b = Bits(7)
    b.put(8, 100)
    b.put(8, 0)
    b.put(8, 31)
    b.ue(0, 3)
    b.flag(v == 7)
    b.ue(2, 2)
    b.flag(0, 0)
    b.ue(1, v % 3)
    if v % 3 == 0:
        b.ue(2)
    if v % 3 == 1:
        b.flag(v == 4)
        b.se(-1, 1)
        b.ue(0)
    b.ue(6)
    b.flag(0)
    b.ue(11, 8)
    b.flag(not (v & 1))
    if v & 1:
        b.flag(1)
    b.flag(1, 0, 0)
    sps = b.finish()
    p = Bits(8)
    p.ue(0, 0)
    p.flag(v & 2, 1)
    p.ue(1 if v in (3, 4, 5) else 0)
    if v in (3, 4, 5):
        p.ue(v)
        p.flag(0)
        p.ue(2)
    p.ue(2, 1)
    p.flag(v & 1)
    p.put(2, 1)
    p.se(0, 0, 0)
    p.flag(v & 4, 0, v & 1)
    return sps, p.finish()


def slice_nal(nal, raw_type, v, previous=0, *, mmco_overflow=False, no_rpl_end=False, missing_pps=False):
    b = Bits(nal)
    ref = 0 if v == 0 else 2
    b.data = f"{(ref << 5) | nal:08b}"
    kind, idr = raw_type % 5, (previous if nal == 19 else nal) == 5
    b.ue(0, raw_type, int(missing_pps))
    if v == 7:
        b.put(2, 2)
    b.put(5, 17)
    field = bool(v & 1 and v & 2)
    if v & 1:
        b.flag(field)
        if field:
            b.flag(v & 4)
    if idr:
        b.ue(3)
    if v % 3 == 0:
        b.put(6, 51)
        if not field:
            b.se(-3)
    if v % 3 == 1 and v != 4:
        b.se(-5)
        if not field:
            b.se(4)
    if v & 1:
        b.ue(int(v == 7))
    if kind == 1:
        b.flag(1)
    l0, l1 = 2, 1
    if kind in (0, 1, 3):
        b.flag(v & 4)
        if v & 4:
            l0 = 3
            b.ue(l0)
            if kind == 1:
                b.ue(l1)
    for side in range((kind not in (2, 4)) + (kind == 1)):
        b.flag(1)
        if no_rpl_end:
            for i in range(33):
                b.ue(1, 1)
        else:
            for op in (0, 1, 2, 3):
                b.ue(op)
                if op < 3:
                    b.ue(5 if side else 3)
    if ((v & 1) and kind in (0, 3)) or kind == 1:
        b.ue(2)
        if v != 7:
            b.ue(3)
        for last in ([l0, l1] if kind == 1 else [l0]):
            for index in range(last + 1):
                b.flag(not (index & 1))
                if not (index & 1):
                    b.se(-17, 11)
                if v != 7:
                    b.flag(1)
                    b.se(-127, 2, 3, 33)
    if ref:
        if idr:
            b.flag(1, 0)
        else:
            b.flag(1)
            if mmco_overflow:
                for i in range(67):
                    b.ue(5)
            else:
                for op in (1, 2, 3, 4, 5, 6, 0):
                    b.ue(op)
                    if op in (1, 3):
                        b.ue(877)
                    if op == 2:
                        b.ue(3)
                    if op in (3, 6):
                        b.ue(1)
                    if op == 4:
                        b.ue(6)
    if (v & 2) and kind not in (2, 4):
        b.ue(2)
    b.se(-30)
    if kind in (3, 4):
        if kind == 3:
            b.flag(1)
        b.se(20)
    if v & 4:
        b.ue(v % 3)
        if v % 3 != 1:
            b.se(-3, 6)
    if v in (3, 4, 5):
        b.put(6, 32)
    if v & 2:
        b.flag(*([1] * (-len(b.data) % 8)))
    b.put(16, 0xb381)
    return b.finish()


def history():
    events, expected = [], []

    def read(kind, data, valid):
        events.append(event(0, kind, data))
        expected.append((kind, valid))

    for v in range(8):
        sps, pps = parameters(v)
        for raw_type in range(10):
            events.append(event(1))
            read(7, sps, True)
            read(8, pps, True)
            nal = 5 if raw_type % 5 in (2, 4) and v & 1 else 1
            part = slice_nal(nal, raw_type, v)
            read(nal, part, True)
            # A redundant main slice does not establish the auxiliary picture.
            read(19, slice_nal(19, raw_type, v, previous=nal), v != 7)
            for n in (1, len(part) // 3, len(part) - 3):
                read(nal, part[:n], None)
    events.append(event(1))
    read(19, slice_nal(19, 2, 3), False)
    read(1, slice_nal(1, 0, 3), False)
    for kind, payload in zip((7, 8), parameters(3)):
        read(kind, payload, True)
    read(1, slice_nal(1, 0, 3, mmco_overflow=True), False)
    read(1, slice_nal(1, 0, 3, no_rpl_end=True), True)
    read(5, slice_nal(5, 0, 3), False)
    read(1, slice_nal(1, 1, 3, missing_pps=True), False)
    return b"".join(events), expected
