"""Compare partial input and output slice schedules on the public FFmpeg APIs."""
import argparse
import json
from pathlib import Path
import subprocess
import struct
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe, run
from swscale.slices.check import cases as streaming_windows


def cases():
    yield from streaming_windows()
    for src, dst in (("gray", "gray"), ("gbrap", "rgba"), ("yuv420p", "yuv444p16le")):
        for dw, dh in ((57, 9), (15, 79)):
            for step in (-2, -4, -8):
                for bottom in (0, 1):
                    for flags in (1, 8, 32, 128, 256, 1024):
                        yield src, dst, 41, 64, 5, 10, 32, step, bottom, dw, dh, flags


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    with TemporaryDirectory(prefix="vive-sws-schedule-") as tmp:
        exes = [Path(tmp) / name for name in ("stock", "vive")]
        builds = [(a.stock.resolve(), None), (a.vive.resolve(), a.link.resolve())]
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, a.cc, link)
        results = run(*exes, cases, backed=True)
        results["raw_visible_frames"] = run(*exes, cases, visible=True)["frames"]
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, a.cc, link, HERE / "frame_probe.c")
        rendered = 0
        for cpu in ("0", "1"):
            expected, actual = (subprocess.check_output([exe, cpu]) for exe in exes)
            if expected != actual:
                raise ValueError(f"send/receive status or output buffers differed for CPU policy {cpu}")
            pos = 0
            while pos < len(actual):
                status = struct.unpack_from("=7i", actual, pos)
                if status[0] < 0 or status[1] >= 0 or min(status[2], status[5], status[6]) < 0:
                    raise ValueError(f"incomplete partial output frame: {status}")
                size, = struct.unpack_from("=Q", actual, pos + 28)
                pos += 36 + size
                rendered += 1
        results["partial_output_frames"] = rendered
        print(json.dumps(results, indent=2))
