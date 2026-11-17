"""Compare x86 dispatch, rounding and full row writes with stock FFmpeg."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from swscale.registered.check import probe, run

HEADER = struct.Struct('=7I')
RECORD = HEADER.size + 336


def compare(stock, candidate):
    a, b = (subprocess.check_output([exe]) for exe in (stock, candidate))
    if len(a) != len(b) or len(a) % RECORD:
        raise ValueError(f'different callback sets or incomplete rows: {len(a)} / {len(b)} bytes')
    for off in range(0, len(a), RECORD):
        if a[off:off + RECORD] != b[off:off + RECORD]:
            i = next(i for i in range(RECORD) if a[off + i] != b[off + i])
            raise ValueError(f'mask, format, flags, mode, width, alignment, phase {HEADER.unpack_from(a, off)}, '
                             f'byte {i - HEADER.size}: stock {a[off+i]}, checked {b[off+i]}')
    return len(a) // RECORD


def frames():
    # Bilinear selects the one/two-row YUYV paths, bicubic selects the
    # signed multi-tap filter. The last two rows use scalar callbacks.
    for src in ('yuv422p', 'yuva444p16le'):
        for dst in ('yuyv422', 'yuv420p', 'nv12', 'nv21'):
            for flags in (2, 2 | (1 << 18), 4, 4 | (1 << 18), 4 | (1 << 19)):
                for w, h, dw, dh, si, di, split in ((89, 30, 65, 17, 0, 0, 0),
                                                      (17, 8, 71, 21, 5, 10, 4)):
                    yield src, dst, w, h, si, di, 64, split, 0, dw, dh, flags


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--vive', type=Path, required=True)
    p.add_argument('--link', type=Path, required=True)
    p.add_argument('--cc', default='clang')
    args = p.parse_args()
    with TemporaryDirectory() as d:
        paths = [Path(d) / n for n in ('stock', 'checked')]
        for path, build, link in zip(paths, (args.stock, args.vive), (None, args.link)):
            probe(build.resolve(), path, args.cc, link, source=HERE / 'probe.c')
        print(f'{compare(*paths)} x86 callback rows')
        for path, build, link in zip(paths, (args.stock, args.vive), (None, args.link)):
            probe(build.resolve(), path, args.cc, link)
        print(run(*paths, frames, backed=True))
