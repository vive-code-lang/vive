"""Compare the ISO HEVC muxer's Surface and pinned C parameter-set readers."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from h26x.bit_fixtures import ue
from h26x.hevc_vps.check import ptl, u


def packet(kind, syntax, layer=0):
    bits = f"0{kind:06b}{layer:06b}001" + syntax + "1"
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def vps(split, mask, named, sublayers, invalid, salt):
    maximum = 6
    prefix = ("0011" + "11" + u(maximum, 6) + u(sublayers, 3) + "1" + "1" * 16
              + ptl(1, sublayers + 1, 1, {1}, salt)
              + "0" + ue(3) + ue(2) + ue(1) + u(maximum, 6) + ue(0)
              + "01")
    prefix += "1" * (-len(prefix) % 8)
    prefix += ptl(0, sublayers + 1, 1, {1}, salt + 1)
    widths = [(3 if invalid else 1) + (i & 1) for i in range(mask.bit_count())]
    prefix += str(int(split)) + u(mask, 16)
    for width in (widths[:-1] if split else widths):
        prefix += u(width - 1, 3)
    prefix += str(int(named))
    for i in range(1, maximum + 1):
        if named:
            prefix += u(i * 9, 6)
        if not split:
            for j, width in enumerate(widths):
                prefix += u((i + j + salt) % (1 << width), width)
    return packet(32, prefix)


def sps(layer, maximum, vps_id, stop, salt):
    prefix = u(vps_id, 4) + u(maximum, 3)
    multi = layer and maximum == 7
    if not multi:
        prefix += "1" + ptl(1, maximum + 1, 2, {2, 4}, salt)
    prefix += ue(3)
    if multi:
        prefix += "1" + u(15, 8)
    else:
        prefix += ue(3) + "0" + ue(64) + ue(32) + "1" + ue(1) * 4 + ue(2) * 2
    prefix += ue(4)
    if not multi:
        prefix += "0" + ue(1) * 3
    prefix += ue(1) * 6
    if salt & 1:
        prefix += "1" + ("0" if multi else "") + "1"
        for size in range(4):
            for matrix in range(2 if size == 3 else 6):
                if matrix == 0:
                    prefix += "1" + ue(0) * ((16 if size == 0 else 64) + (size > 1))
                else:
                    prefix += "0" + ue(1)
    else:
        prefix += "0"
    prefix += "111" + u(87, 8) + ue(1) + ue(2) + "1"
    if stop == "short-count":
        return packet(33, prefix + ue(65), layer)
    if stop == "short-underflow":
        return packet(33, prefix + ue(1) + ue(500) + ue(20), layer)
    prefix += ue(3) + ue(1) + ue(2) + (ue(1) + "1") * 3
    prefix += "10" + ue(3) + "1" + "01" + "00" + "1"
    prefix += "0" + ue(0) + ue(0) + "1"
    if stop == "long-count":
        return packet(33, prefix + ue(32), layer)
    prefix += ue(2) + "0" * (2 * 9) + "111"
    # VUI: extended aspect, overscan, video color, chroma, windows,
    # timing, three RPS references, then minimum segmentation.
    prefix += "1" + "1" * 8 + "0" * 32 + "11" + "1" + "01111" + "0" * 24
    prefix += "1" + ue(2) * 2 + "0101" + ue(1) * 4
    prefix += "1" + "0" * 64 + "1" + ue(3) + "1" + "110" + "0" * 23
    for _ in range((maximum if not multi else (salt + vps_id) % 7) + 1):
        prefix += "01" + ue(1) + ue(0) + (ue(1) * 2 + "1") * 2
    prefix += "1010" + ue(17) + ue(2) * 4
    return packet(33, prefix, layer)


def cases(samples):
    for salt, split, named, mask, layers in product(range(3), (0, 1), (0, 1),
            (0, 0x1000, 0x3000, 0x1400, 0xf001, 0xf0ff), (0, 1, 4)):
        yield "layer dimensions", 0, salt, 0, 0, vps(split, mask, named, layers, salt == 2, salt)
    for salt, layer, layers, count, stop in product(range(3), (0, 2), (0, 2, 7),
            (0, 8), ("short-count", "short-underflow", "long-count", "vui")):
        yield stop, 1, salt, layer, count, sps(layer, layers, 3, stop, salt)
    for salt, tiles, wavefront in product(range(16), (0, 1), (0, 1)):
        raw = packet(34, ue(salt) + ue(0) + "0" * 7 + ue(1) * 3 + "001" + ue(2)
                     + ue(0) * 2 + "0000" + str(tiles) + str(wavefront))
        for stop in range(2, len(raw) + 1):
            yield "PPS truncation", 2, salt, 0, 0, raw[:stop]
    seen = set()
    for directory in (samples / "hevc", samples / "hevc-conformance"):
        for path in sorted(directory.iterdir()):
            if path.suffix.lower() not in (".bit", ".bin", ".hevc", ".h265"):
                continue
            with path.open("rb") as f:
                data = f.read(256 * 1024)
            starts = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", data))
            for start, following in zip(starts, starts[1:]):
                raw = data[start.end():following.start()]
                if len(raw) < 2:
                    continue
                kind = (raw[0] >> 1) & 63
                if kind not in (32, 33, 34):
                    continue
                rbsp = raw[:2] + raw[2:].replace(b"\0\0\3", b"\0\0")
                if rbsp not in seen:
                    seen.add(rbsp)
                    layer = ((raw[0] & 1) << 5) | (raw[1] >> 3)
                    seed = len(seen) % 256
                    yield "FATE parameter NALs", kind - 32, seed, layer, 16, rbsp
                    # Truncated VPS and PPS have bounded control flow in the
                    # stock reader. A malformed SPS RPS can ask it to iterate
                    # billions of times, so use explicit malformed SPS above.
                    if kind in (32, 34):
                        for stop in range(2, len(rbsp)):
                            yield "FATE VPS/PPS truncations", kind - 32, seed, layer, 16, rbsp[:stop]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock_build", type=Path)
    p.add_argument("library", type=Path)
    p.add_argument("samples", type=Path)
    args = p.parse_args()
    library = args.library.resolve()
    exe = library.parent / "check-mux-parameters"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE.parents[1] / "service_check.mk",
                    f"CHECK_SOURCE={HERE / 'check.c'}", f"CHECK_LIB={library}",
                    f"CHECK_OUT={exe}", exe], cwd=args.stock_build, check=True)
    records = bytearray()
    names = []
    for label, kind, seed, layer, vps_count, data in cases(args.samples):
        names.append(label)
        records += struct.pack(">IBBBB", len(data), kind, seed, layer, vps_count) + data
    subprocess.run([exe], input=records, check=True)
    print(", ".join(f"{label}: {n}" for label, n in Counter(names).items()))


if __name__ == "__main__":
    main()
