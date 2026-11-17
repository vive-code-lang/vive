"""Compare ARM32 NEON dispatch against separately linked FFmpeg 8.1.1 libraries."""
import argparse
import itertools
import json
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from registered.check import probe, run

YUV = ("nv12", "nv21", "yuv420p", "yuv422p")
RGB = ("rgba", "argb", "bgra", "abgr")


def forward(*, raw=False):
    for source, target in itertools.product(YUV, RGB):
        for width, height, flip, out, padding, split, bottom in (
            (16, 6, 0, 0, 0, 0, 0), (32, 8, 5, 1, 17, 2, 1), (48, 8, 6, 1, 7, 2, 0),
            (16, 8, 2, 0, 31, 1, 0), (32, 6, 7, 1, 9, 3, 1), (32, 4, 5, 1, 3, 1, 1),
            (31, 6, 5, 1, 15, 0, 0), (16, 5, 0, 1, 13, 0, 0),
        ):
            if split % 2 and source != "yuv422p":
                continue
            if raw and (split % 2 or width % 16 or height % 2):
                continue
            base = source, target, width, height, flip, out, padding, split, bottom, width, height
            for flags in (16, 2 | (1 << 18)):
                yield *base, flags
            # Non-default colorspace and range reach the prepared signed NEON coefficients.
            yield *base, 2, 0, 0, -1, 0, 117489, 138438, 13975, 34925
            yield *base, 16, 1, 1, -1, 0, 110013, 140363, 12277, 42626



def reverse(*, raw=False):
    # Pristine VSTMIA needs aligned Y addresses. The independent reverse
    # check covers byte-unaligned destinations with a byte-store control.
    for w, h, si, di, pad, split, bottom in ((16, 2, 0, 0, 0, 0, 0), (20, 6, 1, 3, 8, 0, 0),
                                             (32, 6, 0, 1, 16, 2, 0), (48, 8, 1, 2, 12, 6, 1),
                                             (28, 5, 1, 3, 4, 0, 0), (12, 6, 0, 1, 8, 0, 0)):
        if raw and (h % 2 or split):
            continue
        base = "rgba", "nv12", w, h, si, di, pad, split, bottom, w, h
        for flags in (16, 16 | (1 << 18)):
            yield *base, flags
            yield *base, flags, 1, 0, -1, 0, 117489, 138438, 13975, 34925

def check(stock, candidate, link, cc, runner, directory):
    binaries = [directory / name for name in ("stock", "vive")]
    def build(source):
        for exe, path, extra in zip(binaries, (stock, candidate), (None, link)):
            probe(path, exe, cc, extra, source, cflags=("-static", "-D_GNU_SOURCE"))
    build(HERE.parent / "registered/probe.c")
    result = {"backed_forward": run(*binaries, forward, backed=True, runner=runner),
              "raw_forward": run(*binaries, lambda: forward(raw=True), runner=runner, visible=True, tight=True),
              "backed_reverse": run(*binaries, reverse, backed=True, runner=runner),
              "raw_reverse": run(*binaries, lambda: reverse(raw=True), runner=runner, visible=True, tight=True)}
    build(HERE / "alias.c")
    expected, actual = (subprocess.check_output([*runner, exe]) for exe in binaries)
    if actual != expected:
        i = next(i for i, ab in enumerate(zip(actual, expected)) if ab[0] != ab[1])
        raise ValueError(f"alias image {i // 10244}, byte {i % 10244}")
    result["aliased_forward_images"] = len(actual) // 10244
    build(HERE / "guard.c")
    frames = faults = 0
    for source, target, sign, backed in itertools.product(YUV, RGB, (-1, 1), (0, 1)):
        # The planar table selector requires two-line destinations even after
        # the ARM dispatcher installs its direct writer. NV12/NV21 admit one.
        if backed and source not in YUV[:2]:
            continue
        for tail in ((0, 11, 32) if backed else (0,)):
            args = list(map(str, (source, target, sign, backed, tail)))
            expected = subprocess.check_output([*runner, binaries[0], *args, "0"])
            original = subprocess.run([*runner, binaries[0], *args, "1"], capture_output=True)
            if original.returncode == 77:
                faults += 1
            elif original.returncode or original.stdout != expected:
                raise ValueError((*args, "stock", original.returncode))
            actual = subprocess.run([*runner, binaries[1], *args, "1"], capture_output=True)
            if actual.returncode or actual.stdout != expected:
                raise ValueError((*args, "Vive", actual.returncode))
            frames += 1
    result.update(guarded_forward_slices=frames, original_guard_faults=faults)
    build(HERE / "reverse_slice.c")
    frames = faults = 0
    for sign, bottom, backed, accurate in itertools.product((-1, 1), (0, 1), (0, 1), (0, 1)):
        for extra in ((0, 13, 147) if backed else (0,)):
            args = list(map(str, (sign, bottom, backed, extra, accurate)))
            expected = subprocess.check_output([*runner, binaries[0], *args, "0"])
            original = subprocess.run([*runner, binaries[0], *args, "1"], capture_output=True)
            if original.returncode == 77:
                faults += 1
            elif original.returncode or original.stdout != expected:
                raise ValueError((*args, "stock reverse slice", original.returncode))
            actual = subprocess.run([*runner, binaries[1], *args, "1"], capture_output=True)
            if actual.returncode or actual.stdout != expected:
                raise ValueError((*args, "Vive reverse slice", actual.returncode))
            frames += 1
    result.update(guarded_reverse_images=frames, original_reverse_faults=faults)
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "link"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--runner", default="")
    args = p.parse_args()
    with TemporaryDirectory() as directory:
        print(json.dumps(check(args.stock.resolve(), args.vive.resolve(), args.link.resolve(),
                               args.cc, shlex.split(args.runner), Path(directory)), indent=2))
