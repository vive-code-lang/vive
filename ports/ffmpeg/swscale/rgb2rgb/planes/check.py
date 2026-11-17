"""Compare public plane layout and doubling, and the selected byte-lane functions."""
import argparse
from itertools import product
import json
import signal
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from registered.check import probe, run
from frame_checks import matching_frames


def cases():
    for planar, packed in (("yuv420p", "nv12"), ("yuv420p", "nv21"),
                           ("yuv444p", "nv24"), ("yuv444p", "nv42")):
        for sf, df in ((planar, packed), (packed, planar)):
            for w, h in ((3, 3), (16, 4), (31, 8), (64, 8)):
                for si, di in ((0, 0), (7, 1), (1, 7)):
                    for split, bottom in ((0, 0), (2, 0), (2, 1)) if h % 2 == 0 else ((0, 0),):
                        yield sf, df, w, h, si, di, 16, split, bottom, w, h, 16
    # YUV410's chroma planes double in both axes. The middle scanlines
    # exercise MMX rounded quarter phases on its 16-sample prefix and the
    # scalar continuation, including the one-column source.
    for w, h in ((3, 4), (8, 8), (35, 12), (63, 12), (64, 8), (79, 12), (96, 12), (128, 16)):
        for df in ("yuv420p", "yuva420p"):
            for si, di in ((0, 0), (7, 15), (2, 5)):
                for split, bottom in ((0, 0), (4, 0), (4, 1)) if h > 4 else ((0, 0),):
                    yield "yuv410p", df, w, h, si, di, 16, split, bottom, w, h, 16


def lane_cases():
    widths = (1, 3, 4, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 127)
    for op, w in product((0, 1, 2), widths):
        pitch = (w + 23) & ~15
        packed = (2 * w + 31) & ~15
        offsets = ((-897, 913), (0, 0), (-1, 1), (-16, 16), (16, 8),
                   (-41, -42), (3, 12), (33, -17), (17, 913))
        if op == 2:
            offsets = ((-897, 0), (-32, 0), (-1, 0), (0, 0), (1, 0), (16, 0), (33, 0))
        for da, db in offsets:
            for h, signs in ((1, 0), (3, 0), (3, 1), (3, 2), (3, 3), (3, 5), (3, 7)):
                yield (op, w, h, da, db, -packed if signs & 1 else packed,
                       -pitch if signs & 2 else pitch, -pitch if signs & 4 else pitch)
            if op < 2 and w >= 16:
                # Several logical rows occupy the same physical output bytes.
                yield (op, w, 3, da, db, 16, 7, -7)


def footprint(stock, vive):
    faults = []
    for cpu in ("0", "1"):
        for mode in ("guard", "guard-reverse", "guard-alias", "guard-lane", "guard-lane-alias"):
            original = subprocess.run([stock, cpu, mode], cwd=stock.parent)
            if original.returncode in (-signal.SIGSEGV, -signal.SIGBUS):
                faults.append([cpu, mode, -original.returncode])
            else:
                original.check_returncode()
            subprocess.run([vive, cpu, mode], cwd=vive.parent, check=True)
        for mode in ("raw", "legacy", "graph"):
            expected = bytearray(subprocess.check_output([stock, cpu, mode]))
            if mode == "raw":
                # The raw caller promises just one sample on each final physical row.
                for p in range(2):
                    expected[(2 * p + 1) * 64 + 1] = 0xcb
            if subprocess.check_output([vive, cpu, mode]) != expected:
                raise ValueError(f"YUV410 interpolation differs across {mode} with CPU policy {cpu}")
    return faults


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / arm for arm in ("stock", "vive"))
        probe(args.stock.resolve(), stock, args.cc, None)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve())
        result = run(stock, vive, cases)
        probe(args.stock.resolve(), stock, args.cc, None, HERE / "lanes.c")
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), HERE / "lanes.c")
        result["lane_calls"] = sum(1 for _ in matching_frames(stock, vive, lane_cases))
        probe(args.stock.resolve(), stock, args.cc, None, HERE / "footprint.c")
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), HERE / "footprint.c")
        result["stock_guard_page_signals"] = footprint(stock, vive)
        print(json.dumps(result))
