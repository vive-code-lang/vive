"""Compare EVC packet acceptance, parser metadata and diagnostics through libavcodec."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.bit_fixtures import ue


def units(data):
    pos = 0
    while len(data) - pos >= 4:
        n = struct.unpack_from(">I", data, pos)[0]
        if not n or pos + 4 + n > len(data):
            break
        yield data[pos + 4:pos + 4 + n]
        pos += 4 + n


def framed(*items):
    return b"".join(struct.pack(">I", len(unit)) + unit for unit in items)


def config(groups, width=4):
    out = bytearray(18)
    out[0], out[16], out[17] = 1, width - 1, len(groups)
    for kind, items in groups:
        out += struct.pack(">BH", kind, len(items))
        for data in items:
            out += struct.pack(">H", len(data)) + data
    return bytes(out)


def unit(kind, bits):
    bits = f"0{kind + 1:06b}" + "0" * 9 + bits + "1"
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def picture_sps(depth, chroma, crop, timing):
    bits = ue(0) + f"{1:08b}{63:08b}" + "0" * 64
    bits += "".join(map(ue, (chroma, 320, 176, depth, depth))) + "0" * 13
    bits += ue(0) + ue(0) + ue(1)
    bits += "1" + ue(1) + ue(4) + ue(3) + ue(2) if crop else "0"
    if chroma:
        bits += "0"
    if timing is None:
        return unit(24, bits + "0")
    ticks, scale = timing
    return unit(24, bits + "1" + "0" * 6 + "1" + f"{ticks:032b}{scale:032b}" + "10000")


def histories(clip):
    real = list(units(clip.read_bytes()))
    sps, pps = [next(v for v in real if v[0] >> 1 == k + 1) for k in (24, 25)]
    asc = config([(24, [sps]), (25, [pps])])
    for split in (1, 3, 37):
        yield "intact", [(None, framed(*real[i:i + split])) for i in range(0, len(real), split)]
    for depth, chroma, crop, timing in product((0, 1, 2, 3, 4, 5, 6, 8),
                                              range(4), (0, 1), (None, (1001, 60000), (0, 60), (1, 0))):
        s = picture_sps(depth, chroma, crop, timing)
        frames = [unit(1, ue(0) + ue(2) + "0"), unit(0, ue(0) + ue(1)), unit(0, ue(0) + ue(3))]
        yield "picture metadata", [(config([(24, [s]), (25, [pps])]), framed(*frames))]
    rng = random.Random(57067)
    pictures = [v for v in real if v[0] >> 1 in (1, 2)]
    for _ in range(512):
        source = rng.choice((sps, pps, *pictures[:4]))
        end = rng.randrange(len(source) + 1)
        bad = bytearray(source)
        bad[rng.randrange(len(bad))] ^= 1 << rng.randrange(8)
        yield "packet changes", [(asc, framed(pictures[0])), (None, framed(source[:end], bytes(bad))),
                                 (None, framed(*pictures[1:3]))]
    for length in (0, 1, 3, 0x7ffffff0, 0x80000000, 0xffffffff):
        for tail in (b"", b"\0", b"\xff", b"\0\0", b"\x32\0\xff"):
            yield "signed lengths", [(asc, struct.pack(">I", length) + tail)]
    for n in range(len(asc) + 1):
        yield "configuration truncation", [(asc[:n], framed(pictures[0])),
                                           (asc, framed(pictures[1])), (None, framed(sps, pps, pictures[2]))]
    for width, kind in product(range(1, 5), (0, 24, 25, 26, 27, 28, 63)):
        yield "configuration arrays", [(config([(kind, [sps, b"", pps])], width), framed(pictures[0])),
                                       (None, framed(*real[:4]))]


def invoke(command, batches):
    wire = bytearray()
    for _, batch in batches:
        for i, (extra, packet) in enumerate(batch):
            mode = int(i == 0) | (int(extra is not None) << 1)
            extra = extra or b""
            wire += struct.pack(">BII", mode, len(packet), len(extra)) + extra + packet
    out = subprocess.run([command], input=wire, capture_output=True, check=True)
    return out.stdout, re.sub(rb" @ 0x[\da-fA-F]+", b"", out.stderr)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("clip", type=Path)
    args = p.parse_args()
    batches = list(histories(args.clip))
    binaries = []
    for b in (args.stock.resolve(), args.vive.resolve()):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "evc-parser-client"], cwd=b, check=True)
        binaries.append(b / "evc-parser-client")
    a, b = [invoke(exe, batches) for exe in binaries]
    if a != b:
        for i, batch in enumerate(batches):
            l, r = [invoke(exe, [batch]) for exe in binaries]
            if l != r:
                raise ValueError(f"history {i} {batch[0]}: metadata/bytes match {l[0] == r[0]}, "
                                 f"diagnostics {l[1][:280]!r} vs {r[1][:280]!r}")
        raise ValueError("combined parser output differs")
    print(f"{len(batches)} matching parser histories, {sum(len(seq) for _, seq in batches)} packet calls, "
          f"{len(a[1].splitlines())} diagnostic lines")
    print(dict(Counter(name for name, _ in batches)))


if __name__ == "__main__":
    main()
