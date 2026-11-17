"""Exercise filter descriptors with streaming slices, frame API and marked raw callbacks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.frame_checks import matching_frames
from swscale.registered.check import probe

PAIRS = (("gray", "gray"), ("yuv420p", "nv12"), ("nv21", "yuv444p"),
         ("yuva420p", "yuva444p"), ("yuva444p10be", "yuva422p12le"),
         ("rgb24", "yuv420p"), ("rgba", "yuva444p"), ("gbrap", "yuva420p"),
         ("ya8", "rgba"), ("yuv420p", "rgb24"), ("yuva420p", "bgra"),
         ("yuv420p", "gbrp"), ("gbrap16le", "gbrap16be"),
         ("yuv422p", "yuyv422"), ("gray16le", "grayf32le"))


def cases():
    for sf, df in PAIRS:
        for sw, sh, dw, dh in ((7, 7, 13, 13), (29, 18, 11, 7), (15, 12, 19, 12)):
            for flags in (1, 2, 4, 16, 512):
                for dynamic, split in ((0, 0), (0, 2), (1, 0)):
                    for reverse in (0, 1):
                        yield sf, df, sw, sh, dw, dh, flags, 0, dynamic, split, reverse


def run(stock, vive, link, cc, directory):
    exes = [directory / name for name in ("stock", "vive")]
    builds = ((stock, None), (vive, link))
    counts = Counter()
    for name in ("callback_probe.c", "horizontal_probe.c"):
        traces = []
        for (build, archive), exe in zip(builds, exes):
            probe(build, exe, cc, archive, HERE / name)
            traces.append(subprocess.check_output([exe], text=True).splitlines())
        if traces[0] != traces[1]:
            i = next((i for i, (a, b) in enumerate(zip(*traces)) if a != b), min(map(len, traces)))
            raise ValueError(f"{name} trace line {i + 1}: {traces[0][i:i+1]} / {traces[1][i:i+1]}")
        counts["callback_configurations"] += sum(row.startswith("case ") for row in traces[0])
        counts["descriptor_return_codes"] += sum(row.startswith("row ") for row in traces[0])
    for (build, archive), exe in zip(builds, exes):
        probe(build, exe, cc, archive, HERE.parent / "resize_probe.c")
    for cpu, case, _ in matching_frames(*exes, cases):
        counts["sws_scale_frame" if case[8] else "sws_scale"] += 1
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vive-sws-descriptors-") as tmp:
        print(json.dumps(run(args.stock.resolve(), args.vive.resolve(), args.link.resolve(),
                             args.cc, Path(tmp)), indent=2))
