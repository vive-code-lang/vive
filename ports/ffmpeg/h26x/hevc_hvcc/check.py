"""Compare hvcC and Annex B configuration state, including partial updates."""
import argparse
from pathlib import Path
import random
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def parameters(clip):
    data = clip.read_bytes()
    marks = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", data))
    sets = {}
    for i, mark in enumerate(marks):
        kind = data[mark.end()] >> 1 & 63
        if kind in (32, 33, 34) and kind not in sets:
            end = marks[i + 1].start() if i + 1 < len(marks) else len(data)
            sets[kind] = data[mark.end():end]
    return sets


def config(version, width, groups, signature=0):
    head = bytearray(23)
    head[0], head[1], head[2] = version, signature >> 8, signature & 255
    head[21], head[22] = width - 1, len(groups)
    chunks = [bytes(head)]
    for kind, units in groups:
        chunks.append(struct.pack(">BH", kind, len(units)))
        for unit in units:
            chunks.append(struct.pack(">H", len(unit)) + unit)
    return b"".join(chunks)


def inputs(clips):
    rng = random.Random(4407)
    for clip in clips:
        sets = parameters(clip)
        groups = [(kind, [sets[kind]]) for kind in (32, 33, 34)]
        annex = b"".join(b"\0\0\1" + units[0] for _, units in groups)
        normal = config(1, 4, groups)
        yield annex, True
        yield normal, True
        for stop in range(len(normal) + 1):
            yield normal[:stop], True
        for version, signature in ((0, 0x100), (0, 2), (0, 1), (1, 0), (2, 0)):
            for width in (1, 2, 3, 4):
                yield config(version, width, groups, signature), False
                yield config(version, width, groups[::-1], signature), True
                yield config(version, width, [(0xe1, []), (2, [b"", b"\x40\x00"])], signature), True
        for _ in range(300):
            corrupted = bytearray(normal)
            pos = rng.randrange(22, len(corrupted))
            corrupted[pos] ^= 1 << rng.randrange(8)
            yield bytes(corrupted), rng.choice([True, False])
        for size in range(25):
            yield rng.randbytes(size), True


def check(stock, checked, clips):
    records = bytearray()
    n = 0
    for data, reset in inputs(clips):
        for strict in (0, 1):
            initial_width = (0, 1, 2, 4)[n % 4]
            flags = strict | reset << 1 | ((n >> 2) & 1) << 2 | initial_width << 3
            records += struct.pack(">IB", len(data), flags) + data
            n += 1
    runs = []
    for build in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-hvcc-client"],
                       cwd=build, check=True, stdout=sys.stderr)
        run = subprocess.run([build / "hevc-hvcc-client"], input=records, capture_output=True, check=True)
        logs = re.sub(rb" @ 0x[\da-fA-F]+", b"", run.stderr).splitlines()
        runs.append((run.stdout.splitlines(), logs))
    if runs[0] != runs[1]:
        for key, (a, b) in enumerate(zip(runs[0], runs[1])):
            for i, (left, right) in enumerate(zip(a, b)):
                if left != right:
                    raise ValueError(f"record or diagnostic {key}/{i}: {left!r} != {right!r}")
            if len(a) != len(b):
                raise ValueError(f"record/diagnostic count {key}: {len(a)} != {len(b)}")
    print(f"{n} configurations and {len(runs[0][1])} diagnostics matched stock")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("clips", type=Path, nargs="+")
    args = parser.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.clips)
