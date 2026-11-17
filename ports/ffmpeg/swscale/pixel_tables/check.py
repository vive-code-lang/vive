"""Compare the two palette tables and the public scale paths that reuse them."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import matching_frames
from swscale.registered.check import probe
from swscale.pixel_tables.xyz.check import check as check_xyz


def cases():
    for sf in range(7):
        for df in range(10):
            for mode in range(3):
                for space in (1, 5):
                    yield sf, df, mode, space


def compare(stock, candidate):
    a, b = [subprocess.check_output([exe, "--tables"]) for exe in (stock, candidate)]
    stride = 12 + 2 * 256 * 4
    if len(a) != len(b) or len(a) % stride:
        raise ValueError("incomplete palette observations")
    for pos in range(0, len(a), stride):
        if a[pos:pos + stride] != b[pos:pos + stride]:
            names = struct.unpack_from("=3I", a, pos)
            off = next(i for i in range(stride) if a[pos+i] != b[pos+i])
            raise ValueError(f"palette input/output/trial {names}, byte {off - 12}")
    accepted = refused = 0
    for _, _, frame in matching_frames(stock, candidate, cases, accepts_refusal=lambda _: True):
        if min(struct.unpack_from("=ii", frame)) < 0:
            refused += 1
        else:
            accepted += 1
    return {"palette_pairs": len(a) // stride, "two_frame_contexts": accepted, "matching_refusals": refused}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory() as temp:
        ref, cand = Path(temp) / "stock", Path(temp) / "vive"
        probe(args.stock.resolve(), ref, args.cc, None, source=HERE / "probe.c")
        probe(args.vive.resolve(), cand, args.cc, args.link.resolve(), source=HERE / "probe.c")
        palette = compare(ref, cand)
        xyz = check_xyz(args.stock.resolve(), args.vive.resolve(), args.link.resolve(), args.cc, Path(temp))
        print(json.dumps({"palette": palette, "xyz": xyz}, indent=2))
