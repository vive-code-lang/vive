"""Compare complete legacy sws_scale output allocations for the direct YUV writers."""
import argparse
import json
from functools import partial
from pathlib import Path
import sys
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
from registered.check import probe, run
from alias_cases import compare_aliases
from dither_cases import dither_cases
from gbr_cases import cases as gbr_cases
from nv_rgb_cases import cases as nv_rgb_cases


def cases(word_order="le"):
    # Odd widths distinguish real pixels from each native writer's tail stores.
    for sub in ("yuv420p", "yuv422p", "yuva420p"):
        for packed in ("rgb24", "bgr24", "rgb0", "bgr0", "rgba", "bgra"):
            for width in (1, 7, 8, 9, 16, 17, 24, 31, 32, 37):
                for padding in (0, 7, 32):
                    for src_signs, dst_signs in ((0, 0), (7, 1), (2, 1)):
                        for split, bottom in ((0, 0), (2, 0), (2, 1)):
                            yield sub, packed, width, 6, src_signs, dst_signs, padding, split, bottom, width, 6, 4
                        if sub == "yuv422p" and width <= 8:
                            for bottom in (0, 1):
                                yield sub, packed, width, 6, src_signs, dst_signs, padding, 1, bottom, width, 6, 4
    # The table already encodes wide-channel byte order and alpha position.
    for source in ("yuv420p", "yuv422p", "yuva420p"):
        for target in ("argb", "abgr", "0rgb", "0bgr", "rgb48le", "rgb48be", "bgr48le", "bgr48be"):
            for w, padding in ((1, 0), (7, 4), (9, 1), (16, 0), (31, 13), (32, 32)):
                for src_sign, dst_sign in ((0, 0), (15, 1), (5, 0)):
                    for split, bottom in ((0, 0), (2, 0), (2, 1)):
                        yield source, target, w, 8, src_sign, dst_sign, padding, split, bottom, w, 8, 4
    yield from dither_cases(word_order)
    yield from gbr_cases()
    yield from nv_rgb_cases()


def compare_controls(stock, vive, cpus, runner=()):
    records = 0
    for cpu in cpus:
        expected, observed = (subprocess.run([*runner, exe, cpu], capture_output=True, check=True) for exe in (stock, vive))
        if (expected.stdout, expected.stderr) != (observed.stdout, observed.stderr):
            raise ValueError(f"post-creation colorspace changes differ with CPU dispatch {cpu}")
        records += int(observed.stderr.split()[-1])
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--link", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--runner", type=shlex.split, default=(), help="command prefix for cross-built probes")
    args = parser.parse_args()
    config = (args.vive / "ffbuild/config.mak").read_text().splitlines()
    big = "HAVE_BIGENDIAN=yes" in config
    byteorder = ">" if big else "<"
    frame_cases = partial(cases, "be" if big else "le")
    cpus = ("0", "1")
    if "HAVE_LSX=yes" in config:
        cpus += ("lsx",)
    with TemporaryDirectory() as directory:
        stock, vive = (Path(directory) / arm for arm in ("stock", "vive"))
        probe(args.stock.resolve(), stock, args.cc, None)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve())
        result = run(stock, vive, frame_cases, backed=True, cpus=cpus, runner=args.runner, byteorder=byteorder)
        result["raw_visible"] = run(stock, vive, frame_cases, visible=True, cpus=cpus, runner=args.runner, byteorder=byteorder)["frames"]
        probe(args.stock.resolve(), stock, args.cc, None, HERE / "controls.c")
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), HERE / "controls.c")
        result["colorspace_changes"] = compare_controls(stock, vive, cpus, args.runner)
        fixture = HERE.parent / "registered/alias_probe.c"
        probe(args.stock.resolve(), stock, args.cc, None, fixture)
        probe(args.vive.resolve(), vive, args.cc, args.link.resolve(), fixture)
        result["aliased_frames"] = compare_aliases(stock, vive, cpus, "be" if big else "le", args.runner)
        print(json.dumps(result))
