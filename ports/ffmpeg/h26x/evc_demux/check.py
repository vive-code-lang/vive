"""Compare the EVC demuxer's probe, stream, packet data and AVIO state."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent


def cases(clip):
    raw = clip.read_bytes()
    ends = [0]
    while len(raw) - ends[-1] >= 4:
        pos = ends[-1]
        n = struct.unpack_from(">I", raw, pos)[0]
        if not n or pos + 4 + n > len(raw):
            break
        ends.append(pos + 4 + n)
    for stride, flags in product((1, 5, 71, 237), range(4)):
        yield "intact", raw, flags, stride, len(ends) + 1, 0
    for off in sorted({*range(60), *(min(len(raw), end + d) for end in ends for d in (-1, 0, 1, 3))}):
        if off >= 0:
            yield "truncated", raw[:off], off % 4, 9, len(ends) + 1, 0
    for cap in (1, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
        yield "header allocation", raw, 0, 71, 0, cap
    for prefix in (1, 0, 3, 0x7ffffffc, 0x7fffffff, 0x80000000, 0xffffffff):
        yield "length", struct.pack(">I", prefix) + b"\xff\xff\x99", 1, 1, 3, 0
    for nonidr, idr, has_sps, has_pps in product(range(6), range(2), range(2), range(2)):
        kinds = [24] * has_sps + [25] * has_pps + [0] * nonidr + [1] * idr
        buf = b"".join(struct.pack(">IBB", 2, (k + 1) << 1, 0) for k in kinds)
        yield "probe", buf, 0, 9, 0, 0


def run(tool, records):
    raw = b"".join(struct.pack(">IBBHI", len(data), flags, stride, steps, limit) + data
                   for _, data, flags, stride, steps, limit in records)
    p = subprocess.run([tool], input=raw, capture_output=True, check=True)
    return p.stdout, re.sub(rb' @ 0x[\da-fA-F]+', b'', p.stderr)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("clip", type=Path)
    args = p.parse_args()
    records = list(cases(args.clip))
    executables = []
    for build in (args.stock.resolve(), args.vive.resolve()):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "evc-demux-client"],
                       cwd=build, check=True)
        executables.append(build / "evc-demux-client")
    a, b = [run(tool, records) for tool in executables]
    if a != b:
        for i, case in enumerate(records):
            left, right = [run(tool, [case]) for tool in executables]
            if left != right:
                raise ValueError(f"case {i} {case[0]} bytes {len(case[1])} settings {case[2:]}: "
                                 f"{left[0][:250]!r} vs {right[0][:250]!r}; logs {left[1][:150]!r}/{right[1][:150]!r}")
        raise ValueError("combined output differs")
    print(f"{len(records)} matching demux histories, {len(a[1].splitlines())} diagnostic lines")
    print(dict(Counter(v[0] for v in records)))


if __name__ == "__main__":
    main()
