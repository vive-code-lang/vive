"""Compare YA8 to packed and planar RGB through the two public libswscale APIs."""
import argparse
import json
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from frame_checks import matching_frames
from registered.check import probe, run

OUTPUTS = ("rgb24", "bgr24", "rgba", "bgra", "argb", "abgr",
           "rgb0", "bgr0", "0rgb", "0bgr", "gbrp", "gbrap")
# The eleven legacy filters plus flags affecting the byte RGB output routine.
FLAGS = (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024,
         4 | 0x2000, 4 | 0x40000, 4 | 0x80000)


def raw_cases():
    for fmt in OUTPUTS:
        # Width and height stay equal. This is where the palette shortcuts
        # would be observable if the public scaler ever selected them for YA8.
        for flags in FLAGS:
            for w, h, pad, si, di, split, bottom in (
                (1, 1, 0, 0, 0, 0, 0), (17, 9, 9, 15, 0, 4, 0),
                (35, 12, 32, 0, 15, 5, 1), (64, 7, 16, 5, 10, 0, 0),
            ):
                yield "ya8", fmt, w, h, si, di, pad, split, bottom, w, h, flags
        for src_range in (0, 1):
            for dst_range in (0, 1):
                yield "ya8", fmt, 35, 12, 15, 0, 32, 4, 0, 23, 7, 4, src_range, dst_range


def frame_cases():
    for fmt in OUTPUTS:
        for w, h, dw, dh in ((1, 1, 1, 1), (35, 9, 35, 9), (35, 11, 23, 17)):
            for flags in FLAGS:
                for invert in (0, 1):
                    yield "ya8", fmt, w, h, dw, dh, flags, 0, 1, 0, invert


def check(stock, vive, link, cc, work, *, stock_objects=(), vive_objects=()):
    executables = {}
    for name, build, lib, objects in (("stock", stock, None, stock_objects), ("vive", vive, link, vive_objects)):
        for api, source in (("raw", HERE / "registered/probe.c"), ("frame", HERE / "resize_probe.c")):
            target = work / f"{name}-{api}"
            probe(build, target, cc, lib, source=source, objects=objects)
            executables[name, api] = target
    raw = run(executables["stock", "raw"], executables["vive", "raw"], raw_cases, tight=True)
    frames = sum(1 for _ in matching_frames(executables["stock", "frame"], executables["vive", "frame"], frame_cases))
    return {"raw": raw, "frame_api": frames, "destinations": OUTPUTS, "flags": FLAGS}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="sws-ya8-") as scratch:
        print(json.dumps(check(args.stock.resolve(), args.vive.resolve(), args.link.resolve(), args.cc, Path(scratch)), indent=2))
