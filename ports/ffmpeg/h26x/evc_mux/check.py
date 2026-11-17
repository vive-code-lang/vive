"""Compare EVC configuration bytes, errors and trace output with pinned FFmpeg."""
import argparse
from collections import Counter
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.bit_fixtures import ue


def nal(kind, body=b""):
    payload = bytes([(kind + 1) << 1, 0]) + body
    return struct.pack(">I", len(payload)) + payload


def sps(id, chroma, width, height, luma, depth, seed):
    bits = ue(id) + f"{seed:08b}{seed ^ 123:08b}{0x12345678:032b}{0x98765432:032b}"
    bits += "".join(map(ue, (chroma, width, height, luma, depth))) + "1"
    bits += "0" * (-len(bits) % 8)
    return nal(24, int(bits, 2).to_bytes(len(bits) // 8, "big"))


def cases(clip):
    rng = random.Random(925)
    base = sps(0, 1, 124, 55, 2, 2, 15)
    for seed in range(320):
        groups = [nal(k, rng.randbytes(k % 12 + 2)) for k in rng.choices((0, 1, 25, 26, 27, 28, 62), k=9)]
        groups.insert(rng.randrange(len(groups)), base)
        groups.insert(rng.randrange(len(groups)), sps(rng.randrange(18), rng.choice((0, 1, 2, 3, 4, 259)),
                      rng.randrange(100000), rng.randrange(100000), rng.choice((0, 2, 6, 7, 258)),
                      rng.choice((0, 2, 6, 7, 258)), seed % 256))
        yield b"".join(groups), seed % 256, 0
    real = clip.read_bytes()
    last = 0
    units = []
    while len(real) - last > 4:
        n = struct.unpack_from(">I", real, last)[0]
        unit = real[last:last + 4 + n]
        if not n or len(unit) != 4 + n:
            break
        units.append(unit)
        last += len(unit)
    meta = b"".join(v for v in units if (v[4] >> 1) - 1 in (24, 25, 26, 28))
    for data in (real, meta, base, base + nal(25) + nal(26) + nal(28), nal(25)):
        for complete in (0, 1, 2, 255):
            yield data, complete, 0
            for size in (1, 2, 3, 6, 7, 8, 14, 15, 16, 17, 31):
                yield data, complete, size
    for data in (meta, base):
        for stop in range(len(data) + 1):
            yield data[:stop], stop & 1, 0
    for count in (0, 1, 16, 17):
        yield base * count, 1, 0
    for size in (1, 7, 8, 64, 256):
        yield b"\x01" + rng.randbytes(size - 1), 1, 0
    for size in (65535, 65536, 65537):
        yield base + nal(28, bytes(size - 2)), 1, 0
    for header in range(256):
        unit = bytes((header, 11, 231))
        yield base + struct.pack(">I", len(unit)) + unit, 1, 0
    for trailing in (b"\0", b"\0" * 3, b"\0" * 5, b"\xff" * 5, b"\0\0\0\1\x34"):
        yield base + trailing, 0, 0


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("clip", type=Path)
    args = p.parse_args()
    configs = list(cases(args.clip))
    inputs = b"".join(struct.pack(">IBI", len(data), mode, limit) + data for data, mode, limit in configs)
    outputs = []
    for directory in (args.stock, args.checked):
        directory = directory.resolve()
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "evc-mux-client"],
                       cwd=directory, check=True)
        run = subprocess.run([directory / "evc-mux-client"], input=inputs, capture_output=True, check=True)
        outputs.append(run)
    counts = Counter()
    offset = 0
    for i in range(len(configs)):
        pair = []
        for run in outputs:
            status, io_status, n = struct.unpack_from(">iii", run.stdout, offset)
            pair.append((status, io_status, n, run.stdout[offset + 12:offset + 12 + max(0, n)]))
        if pair[0] != pair[1]:
            raise ValueError(f"case {i}: stock and candidate {(pair[0][0], pair[1][0])}, output lengths "
                             f"{tuple(row[:3] for row in pair)}")
        counts[pair[0][0]] += 1
        offset += 12 + len(pair[0][3])
    if any(len(run.stdout) != offset for run in outputs):
        raise ValueError("unconsumed output")
    if outputs[0].stderr != outputs[1].stderr:
        for i, (a, b) in enumerate(zip(outputs[0].stderr.splitlines(), outputs[1].stderr.splitlines())):
            if a != b:
                raise ValueError(f"trace {i}: {a!r} vs {b!r}")
        raise ValueError("trace lengths differ")
    print(f"{len(configs)} matching writes, {counts}, {len(outputs[0].stderr.splitlines())} matching trace calls")


if __name__ == "__main__":
    main()
