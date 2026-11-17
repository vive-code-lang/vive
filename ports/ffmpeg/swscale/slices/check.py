"""Compare resumable filter windows and their effect on public scaled frames."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe, replacement_object, run


def allocation_trace(build, link, cc, directory):
    flags = [f"-Dav_{name}=sws_case_{name}" for name in ("calloc", "malloc", "mallocz", "freep")]
    obj = replacement_object(build, "libswscale/slice", directory / "slice.o", flags=flags)
    exe = directory / "allocation"
    probe(build, exe, cc, link, HERE / "allocation_probe.c", objects=(obj,))
    return subprocess.check_output([exe])


def cases():
    for sf, df in (("gray", "gray"), ("gray16le", "gray16be"), ("gbrap", "rgba"),
                   ("yuv420p", "yuv444p"), ("yuva420p10le", "yuv422p16be")):
        for w, h, dw, dh in ((13, 8, 31, 19), (25, 48, 16, 17), (41, 96, 7, 9), (9, 32, 11, 95)):
            for split in (0, -2, -4, -8):
                for direction in (0, 1) if split else (0,):
                    for flags in (2, 4, 16, 512):
                        yield sf, df, w, h, 5, 10, 32, split, direction, dw, dh, flags


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    args = p.parse_args()
    with TemporaryDirectory(prefix="vive-sws-window-") as tmp:
        exes = [Path(tmp) / name for name in ("stock", "vive")]
        builds = [(args.stock.resolve(), None), (args.vive.resolve(), args.link.resolve())]
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, args.cc, link, HERE / "windows_probe.c")
        stock, vive = (subprocess.check_output([exe]) for exe in exes)
        if stock != vive:
            raise ValueError("row pointer offsets or window state differed")
        for exe, (build, link) in zip(exes, builds):
            probe(build, exe, args.cc, link)
        results = run(*exes, cases, backed=True)
        results["raw_visible_frames"] = run(*exes, cases, visible=True)["frames"]
        results["private_window_snapshots"] = 96
        for label in ("stock-alloc", "vive-alloc"):
            (Path(tmp) / label).mkdir()
        a, b = (allocation_trace(build, link, args.cc, Path(tmp) / label)
                for (build, link), label in zip(builds, ("stock-alloc", "vive-alloc")))
        if a != b:
            differing = next((i for i, (x, y) in enumerate(zip(a.splitlines(), b.splitlines())) if x != y),
                             min(len(a.splitlines()), len(b.splitlines())))
            raise ValueError(f"filter allocation or cleanup differed at trace line {differing + 1}")
        results["allocation_trials"] = a.count(b"case ")
        print(json.dumps(results, indent=2))
