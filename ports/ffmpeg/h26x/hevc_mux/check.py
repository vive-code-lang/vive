"""Compare HEVC configuration and sample bytes at FFmpeg's real muxer API."""
import argparse
from pathlib import Path
import random
import re
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.mux_check import compare_calls
START = re.compile(rb"\x00\x00(?:\x00)?\x01")


def sets(stream):
    units = []
    starts = list(START.finditer(stream))
    for i, at in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else len(stream)
        data = stream[at.end():end]
        if len(data) >= 2 and data[0] >> 1 & 63 in (32, 33, 34, 39, 40):
            if data not in units:
                units.append(data)
    return units


def record(groups, random_bytes):
    header = bytearray(random_bytes(23))
    header[0], header[22] = 1, len(groups)
    data = bytearray(header)
    for kind, entries in groups:
        data += struct.pack('>BH', kind, len(entries))
        for entry in entries:
            data += struct.pack('>H', len(entry)) + entry
    return bytes(data)


def cases(clips):
    rng = random.Random(8362)
    for path in clips:
        data = path.read_bytes()
        units = sets(data)
        groups = [(kind, [u for u in units if (u[0] >> 1 & 63) == kind]) for kind in (32, 33, 34, 39, 40)]
        # All original layers and repeated parameter sets are retained.
        config = record(groups, rng.randbytes)
        annex = b''.join(b'\0\0\1' + u for u in units)
        for src in (config, annex, data):
            for mode in range(8):
                yield src, mode
        for trunc in sorted({*range(min(30, len(config))), *(rng.randrange(len(config)) for _ in range(40))}):
            for mode in range(4):
                yield config[:trunc], mode
        for _ in range(40):
            bad = bytearray(config)
            i = rng.randrange(22, len(bad))
            bad[i] ^= 1 << rng.randrange(8)
            for mode in range(4):
                yield bytes(bad), mode
        for counts in ((0, 0, 0), (1, 1, 1), (16, 16, 64), (17, 1, 1), (1, 17, 1), (1, 1, 65)):
            arrays = [(kind, [bytes([kind << 1, (i % 2) * 8 + 1])] * n) for i,(kind,n) in enumerate(zip((32,33,34),counts))]
            fixture = record(arrays, rng.randbytes)
            for mode in range(4):
                yield fixture, mode
        for count in (0, 1, 2, 4, 12):
            mixed = [(rng.choice((2, 32, 34, 39, 63, 224)), [rng.choice(units), b'', b'\x00']) for _ in range(count)]
            fixture = record(mixed, rng.randbytes)
            for mode in range(4):
                yield fixture, mode
    for size in range(30):
        for prefix in (b'', b'\x01', b'\0\0\1', b'\0\0\0\1'):
            for mode in range(8):
                yield prefix + rng.randbytes(size), mode




if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path)
    p.add_argument('vive',type=Path)
    p.add_argument('clips',type=Path,nargs='+')
    a=p.parse_args()
    compare_calls(a.stock.resolve(), a.vive.resolve(), HERE, 'hevc-mux-client', cases(a.clips))
