"""Check the native bytes exposed by FFmpeg's twelve-bit fourth-plane resizer."""
import struct

from jpeg_fixtures import make, segment
from progressive_fixtures import make_progressive


SMALL_K = [(2, 2), (1, 1), (1, 1), (1, 1)]


def fourth_scan(packet, bits, width, height):
    """Reuse the original fourth-component entropy in a gray image of equal MCU count."""
    header = bytearray(packet[:2])
    at = 2
    while packet[at+1] != 218:
        end = at + 2 + int.from_bytes(packet[at+2:at+4], "big")
        tag = packet[at+1]
        if tag in (196, 219, 221):
            header.extend(packet[at:end])
        elif tag in (192, 193):
            component, _, quantizer = packet[end-3:end]
            header.extend(segment(tag, struct.pack(">BHHBBBB", bits, height, width, 1,
                                                   component, 17, quantizer)))
        at = end
    last = packet.rindex(b"\xff\xda")
    assert packet[last+4:last+6] == bytes((1, 4))
    return bytes(header) + packet[last:]


def project_stock_alpha(padded, w, h, cw, ch):
    """Predict the output using separately decoded padded gray blocks."""
    pw, ph = (cw+7)//8*8, (ch+7)//8*8
    assert len(padded) == 2*pw*ph
    stride = 2*w
    rows = [bytearray(stride) for _ in range(h)]
    # Valid coded samples outside the fourth component's logical rectangle
    # still occupy the decoded 8x8 blocks in the fresh AVFrame.
    for y in range(min(h, ph)):
        take = 2*min(w, pw)
        rows[y][:take] = padded[2*pw*y:2*pw*y+take]
    for row in rows[:ch]:
        source = [v for v, in struct.iter_unpack("<H", row[:2*cw])]
        for x in range(w):
            a, b = source[x//2], source[min(cw-1, (x+1)//2)]
            struct.pack_into("<H", row, 2*x, (a+b)//2)
    expanded = [bytes(row) for row in rows]
    for y in range(1, h):
        a = expanded[y//2]
        b = a if y == h-1 else expanded[(y+1)//2]
        rows[y][:w] = bytes((p+q)//2 for p, q in zip(a[:w], b[:w]))
    return b"".join(rows)


def geometry_sweep(codec, stock):
    sizes = [(1,1),(2,3),(3,2),(7,7),(8,8),(9,9),(15,16),(16,15),(17,17),
             (18,20),(19,23),(27,21),(31,33),(32,32),(33,31),(48,31),(63,49),(64,64),(71,53)]
    modes = ("interleaved", "separate", "progressive")
    total = 0
    for w, h in sizes:
        for mode in modes:
            if mode == "progressive":
                packet, _, _ = make_progressive(w,h,SMALL_K,precision=12,restart=2)
            else:
                scans = [[0],[1],[2],[3]] if mode == "separate" else None
                packet, _, _ = make(w,h,SMALL_K,scans=scans,precision=12,sof=193,restart=2,seed=w+h)
            iw, ih, layout, size = codec.metadata(packet)
            assert (iw,ih,layout) == (w,h,25)
            actual, consumed = codec.pixels(packet,size)
            ref = stock.decode(packet,"yuva420p16le")
            assert consumed == len(packet) and ref.returncode == 0 and actual == ref.stdout, (w,h,mode)
            total += size
    return {"dimensions":sizes, "scan_orders":modes, "frames":len(sizes)*len(modes),
            "native_raw_bytes":total, "different_bytes":0}
