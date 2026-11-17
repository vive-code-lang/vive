"""Compare VVC muxer parameter records, return codes and consumed bits."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from h26x.bit_fixtures import ue


def u(value, width):
    return f"{value:0{width}b}"


def align(bits):
    return bits + "0" * (-len(bits) % 8)


def packet(kind, bits):
    bits = align(u(kind * 8 + 1, 16) + bits + "1")
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def append_ptl(bits, present, temporal, salt, profiles=None):
    if present:
        bits += u(85 + salt, 7) + u(salt & 1, 1)
    bits += u(64 + salt, 8) + u(salt & 3, 2)
    if present:
        bits += u(salt & 1, 1)
        if salt & 1:
            bits += u(0xa217b9b555ffcc01, 64) + u(123, 7) + u(13, 8) + "0" * 13
        bits = align(bits)
    layers = list(range(temporal - 1, -1, -1))
    bits += "".join(u((i + salt) & 1, 1) for i in layers)
    bits = align(bits) + "".join(u(80 + i + salt, 8) for i in layers if (i + salt) & 1)
    if present:
        n = salt % 4 if profiles is None else profiles
        bits += u(n, 8) + "".join(u(0xa2345678 + i, 32) for i in range(n))
    return bits


def vps(temporal, same_tid, independent, each, mode, salt, profiles=4, subprofiles=None):
    bits = u(5, 4) + u(3, 6) + u(temporal, 3)
    if temporal:
        bits += u(same_tid, 1)
    bits += u(independent, 1)
    for layer in range(4):
        bits += u(layer * 3, 6)
        if layer and not independent:
            single = (layer + salt) & 1
            bits += u(single, 1)
            if not single:
                bits += u(salt & 1, 1)
                for i in range(layer):
                    ref = (i + layer) & 1
                    bits += u(ref, 1) + ("101" if ref and salt & 1 else "")
    if independent:
        bits += u(each, 1)
    if not (each and independent):
        if not independent:
            bits += u(mode, 2)
        if independent or mode == 2:
            bits += u(2, 8) + "0" * 12
    bits += u(profiles - 1, 8)
    specs = []
    for i in range(profiles):
        present = int(i == 0 or (i + salt) % 2)
        tid = temporal if temporal and same_tid else (2 * i + salt) % 7
        specs.append((present, tid))
        if i:
            bits += u(present, 1)
        if not (temporal and same_tid):
            bits += u(tid, 3)
    bits = align(bits)
    for i, (present, tid) in enumerate(specs):
        bits = append_ptl(bits, present, tid, (salt + i) % 16, subprofiles if i == 0 else None)
    return packet(14, bits)


def sps(temporal, subpic, independent, same, salt):
    bits = u(7, 8) + u(temporal, 3) + "01001"
    bits = append_ptl(bits, True, temporal, salt) + "111" + ue(384) + ue(256) + "1" + ue(3) * 4
    if subpic is None:
        bits += "0"
    else:
        bits += "1" + ue(subpic)
        if subpic:
            bits += u(independent, 1) + u(same, 1)
            for i in range(subpic + 1):
                if not same or not i:
                    if i:
                        bits += "0" * 7
                    if i < subpic:
                        bits += "0" * 7
                if not independent:
                    bits += "11"
        bits += ue(2) + "11" + "101" * (1 + subpic)
    return packet(15, bits + ue(4))


def cases(samples):
    yield "full PTL and subprofile tables", 0, 5, vps(6, 0, 0, 0, 2, 3, 256, 255)
    for temporal, same, independent, each, mode, salt in product((0, 2, 6), (0, 1), (0, 1), (0, 1), (0, 2), range(4)):
        yield "multilayer VPS", 0, temporal + 19 * salt, vps(temporal, same, independent, each, mode, salt)
    for temporal, sub, single, same, salt in product((0, 3, 6), (None, 0, 3), (0, 1), (0, 1), (2, 3)):
        src = sps(temporal, sub, single, same, salt)
        yield "SPS subpictures", 1, 13 * salt + temporal, src
        if sub is None:
            for end in range(2, len(src)):
                yield "SPS truncations", 1, 13 * salt + temporal, src[:end]
    seen = set()
    for folder in ("vvc", "vvc-conformance"):
        for path in sorted((samples / folder).iterdir()):
            if not path.is_file():
                continue
            data = path.read_bytes()
            marks = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", data))
            for i, m in enumerate(marks):
                at = m.end()
                if at + 2 > len(data):
                    continue
                kind = data[at + 1] >> 3
                if kind not in (14, 15, 16):
                    continue
                end = marks[i + 1].start() if i+1 < len(marks) else len(data)
                rbsp = data[at:at+2] + data[at+2:end].replace(b'\0\0\3', b'\0\0')
                if rbsp in seen:
                    continue
                seen.add(rbsp)
                seed = len(seen) % 256
                yield "FATE parameter NALs", kind-14, seed, rbsp
                # A truncated SPS can ask stock to iterate UINT_MAX times.
                # Sweep complete SPS prefixes above for known subpicture syntax.
                stop = len(rbsp) if kind != 15 else min(4, len(rbsp))
                for n in range(2, stop):
                    yield "FATE prefix truncations", kind-14, seed, rbsp[:n]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock_build", "library", "samples"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    lib = args.library.resolve()
    exe = lib.parent / "check-vvc-mux-parameters"
    subprocess.run(["make","-f","Makefile","-f",HERE.parents[1]/"service_check.mk",f"CHECK_SOURCE={HERE / 'check.c'}",
                    f"CHECK_LIB={lib}",f"CHECK_OUT={exe}",exe],cwd=args.stock_build,check=True)
    payload = bytearray()
    counts = Counter()
    for family, kind, seed, data in cases(args.samples):
        counts[family] += 1
        payload += struct.pack(">IBB", len(data), kind, seed) + data
    subprocess.run([exe],input=payload,check=True)
    print(", ".join(f"{family}: {n}" for family,n in counts.items()))


if __name__ == "__main__":
    main()
