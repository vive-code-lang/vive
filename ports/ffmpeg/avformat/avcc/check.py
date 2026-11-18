"""Check AVC configuration records, Annex B exports and every container SPS field against stock."""
from argparse import ArgumentParser
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def ue(n):
    bits = f"{n + 1:b}"
    return "0" * (len(bits) - 1) + bits


def sps(profile, poc, aspect, chroma=1):
    bits = f"{profile:08b}1011100010000010" + ue(2)
    if profile in (44, 83, 86, 100, 110, 118, 122, 128, 134, 138, 139, 244):
        bits += ue(chroma) + ("0" if chroma == 3 else "") + ue(2) + ue(1) + "01"
        # One explicit list, then a cancellation at its first coefficient.
        bits += "1" + ue(16) + "0" * ((12 if chroma == 3 else 8) - 1)
    bits += ue(4) + ue(poc)
    if poc == 0:
        bits += ue(3)
    elif poc == 1:
        bits += "0" + ue(1) + ue(2) + ue(3) + ue(0) + ue(2) + ue(3)
    bits += ue(1) + "0" + ue(20) + ue(14) + "101"
    bits += ue(1) * 4 + "11" + f"{aspect:08b}"
    if aspect == 255:
        bits += f"{123:016b}{321:016b}"
    bits += "1"
    return int(bits.ljust((len(bits) + 7) // 8 * 8, "0"), 2).to_bytes((len(bits) + 7) // 8, "big")


def cases(avc):
    rng = random.Random(264)
    units = [n.rstrip(b"\0") for n in re.split(b"\x00\x00(?:\x00)?\x01", avc) if n]
    seq = next(n for n in units if (n[0] & 31) == 7)
    pic = next(n for n in units if (n[0] & 31) == 8)
    prefixed = lambda items: b"".join(b"\0\0\0\1" + item for item in items)
    for count in (0, 1, 2, 31, 32, 33, 254, 255, 256):
        for items in ([seq] * count + [pic], [seq] + [pic] * count,
                      [seq, pic] + [b"\x6d\x83"] * count):
            yield 0, prefixed(items)
    yield 0, prefixed([seq, pic + b"x" * 65536])
    for fmt in (66, 77, 88, 100, 110, 122, 244, 44, 83, 86, 118, 128, 138, 139, 134):
        for order in (0, 1, 2):
            for aspect in (*range(19), 254, 255):
                bits = sps(fmt, order, aspect, (order + 1))
                yield 2, bits
                yield 0, prefixed([b"\x67" + bits, pic])
    for value in (len(seq), 0, 1, 255, 65535):
        for tail in (len(pic), 0, 65535):
            rec = bytes.fromhex("0164001fffe1") + value.to_bytes(2, "big") + seq
            rec += bytes([1]) + tail.to_bytes(2, "big") + pic
            for i in range(len(rec) + 1):
                yield 1, rec[:i]
    for n in range(150):
        data = rng.randbytes(n)
        for k in (0, 1, 2):
            yield k, data
    for i, n in enumerate(units):
        if n[0] & 31 == 7:
            yield 2, n[1:]
            if i < 10:
                for k in range(len(n)):
                    yield 2, n[1:k]


def check(stock, vive, source):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk",
                    f"AVCC_STOCK_SRC={(stock/'src').resolve()}", "avcc-client"], cwd=vive, check=True)
    inputs = []
    for i, (op, data) in enumerate(cases(source.read_bytes())):
        inputs.append(struct.pack(">BI", op, len(data)) + data)
        if i % 17 == 0:
            inputs.append(struct.pack(">BI", op | 128, len(data)) + data)
    subprocess.run([vive / "avcc-client"], input=b"".join(inputs), check=True)
    args = ["-v", "error", "-fflags", "+genpts+bitexact", "-f", "h264", "-i", source,
            "-map", "0:v", "-c:v", "copy", "-movflags", "empty_moov+frag_keyframe", "-f", "mp4", "pipe:1"]
    outputs = [subprocess.check_output([b / "ffmpeg", *args]) for b in (stock, vive)]
    atom = outputs[0].index(b"avcC")
    assert int.from_bytes(outputs[0][atom - 4:atom], "big") > 8
    assert outputs[0] == outputs[1]
    print(f"Fragmented AVC MP4 matched all {len(outputs[0])} bytes")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for n in ("stock", "vive", "sample"):
        p.add_argument(n, type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.sample.resolve())
