"""Exercise the VVC container interfaces on Annex B, vvcC and damaged packets."""
import argparse
from pathlib import Path
import random
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.mux_check import compare_calls


def parameter_nals(src):
    marks = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", src))
    selected = []
    for i, mark in enumerate(marks):
        end = marks[i+1].start() if i+1 < len(marks) else len(src)
        data = src[mark.end():end]
        if len(data) >= 2 and data[1] >> 3 in (12,13,14,15,16,23,24) and data not in selected:
            selected.append(data)
    return selected


def cases(clips):
    rng = random.Random(266)
    for clip in clips:
        src = clip.read_bytes()
        units = parameter_nals(src)
        prefix = b'\0\0\1'
        config = b''.join(prefix + unit for unit in units)
        for data in (src, config, b''.join(prefix + unit for unit in reversed(units))):
            for mode in range(8):
                yield data, mode
        for n in sorted({*range(min(42,len(config))),*(rng.randrange(len(config)) for _ in range(36))}):
            for mode in range(8):
                yield config[:n], mode
        for _ in range(32):
            nl = list(units)
            nl.insert(rng.randrange(len(nl)+1), bytes([rng.randrange(65),rng.randrange(256),128]))
            data = b''.join(rng.choice((prefix,b'\0'+prefix)) + u for u in nl)
            for mode in range(8):
                yield data, mode
    for n in range(20):
        for first in range(248,256):
            for mode in range(4):
                yield bytes((first,)) + rng.randbytes(n), mode
        for head in (b'',b'\0\0\0\1',b'\0\0\1'):
            for mode in range(8):
                yield head + rng.randbytes(n), mode


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock',type=Path)
    parser.add_argument('vive',type=Path)
    parser.add_argument('clips',nargs='+',type=Path)
    args = parser.parse_args()
    compare_calls(args.stock.resolve(), args.vive.resolve(), HERE, 'vvc-mux-client', cases(args.clips))
