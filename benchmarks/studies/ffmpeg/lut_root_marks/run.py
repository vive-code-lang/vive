#!/usr/bin/env python3
"""Count compact packed LUT rows when FFmpeg split retains the original frame."""
import argparse
import array
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE.parent / "board_marked"), str(ROOT)]
from lut import program, raw_input, stock_sdk
from marks import lut_calls, observe
from sources import AFTER, BEFORE, inputs
from benchmarks.toolchain_sources import build_issuer, prepare_core

BASE = "04479ca45bfeaee61f710080fe4b14c1ecdf2764"
ISSUERS = {"base": ("b5fc50f1169d5acbbefb95c9babfddf0ebe26b5f", "held-issuer.patch"),
           "w35": ("786e8562729ee2c57d36aa0ef55851813dd3d748", "w35-issuer.patch"),
           "before": (BEFORE, None), "after": (AFTER, None)}
FORMATS = {"rgb24": ("lut_rgb8", "lut_packed_8bits", "vive_lut_slice_rgb8", 3),
           "rgba64le": ("lut_rgba16", "lut_packed_16bits", "vive_lut_slice_rgba16", 8)}
EXPRESSION = "[0:v]split[a][b];[a]lutrgb=c0=val+1:c1=val+3:c2=val+7:c3=val+11[c];[c][b]hstack"


def core(args, role):
    if role in args.issuers:
        return args.issuers[role]
    pin, patch = ISSUERS[role]
    recipe = dict(base=BASE, patch=HERE / patch) if patch else {}
    if args.stage_only:
        return prepare_core(args.repo, args.cache, pin, **recipe)
    return build_issuer(args.repo, args.cache, pin, args.lake, **recipe)


def transform(raw, pixel):
    width = FORMATS[pixel][-1]
    channels = 3 if width == 3 else 4
    components = array.array("B" if width == 3 else "H", raw)
    if width != 3 and sys.byteorder != "little":
        components.byteswap()
    limit = 255 if width == 3 else 65535
    increments = (1, 3, 7, 11)
    for i, value in enumerate(components):
        components[i] = min(limit, value + increments[i % channels])
    if width != 3 and sys.byteorder != "little":
        components.byteswap()
    return components.tobytes()


def gold(raw, pixel):
    transformed = transform(raw, pixel)
    row = 128 * FORMATS[pixel][-1]
    return b"".join(transformed[i:i+row] + raw[i:i+row] for i in range(0, len(raw), row))


def selection(args, source, issuer):
    manifest = args.artifacts / "compact-procedures.tsv"
    names = ["lut_rgb8", "lut_rgb8_inplace", "lut_rgba16", "lut_rgba16_inplace"]
    rows = source / "ports/ffmpeg/avfilter/lut/row.vive"
    manifest.write_text("".join(f"compact/{n}\t{rows}\t{n}\n" for n in names))
    result = subprocess.check_output([args.lake, "env", "lean", "--run", HERE / "Selected.lean", manifest],
                                     cwd=issuer, text=True)
    return result.splitlines()


def run(args):
    original = json.loads((HERE / "original.json").read_text())
    if args.history:
        return dict(source="original", observations=original)
    names = ["base", "w35"] if args.comparison == "historical" else ["before", "after"]
    if args.comparison == "all":
        names = list(ISSUERS)
    roles = {r: (inputs(args, "slice", r), core(args, r)) for r in names}
    if args.stage_only:
        return dict(sources={r:dict(port=str(p),core=str(c)) for r,(p,c) in roles.items()})
    if args.select:
        return dict(selections=selection(args, *roles["w35"]))
    sdk = stock_sdk(args)
    base = next(iter(roles.values()))[0]
    actors = {"stock": (sdk / "ffmpeg_g", "stock")}
    for name, (source, compiler) in roles.items():
        actors[name] = (program(args, sdk, source, compiler, "w35-" + name, "local"), "local")
        if name in ("base", "w35"):
            actors[name + "-dispatch"] = (program(args, sdk, source, compiler, "w35-" + name, "external"), "external")
    if args.controls:
        for name in ("packed", "components"):
            actors["control-" + name] = (args.controls.resolve() / name / "ffmpeg_g", "control")
    rows = []
    for pixel in list(FORMATS) if args.full else ["rgb24"]:
        root, stock_marker, checked_marker, _ = FORMATS[pixel]
        source = raw_input(actors["stock"][0], base, args.artifacts, pixel)
        expected = gold(source.read_bytes(), pixel)
        for name, (binary, placement) in actors.items():
            output = args.artifacts / (pixel + "-" + name + ".raw")
            trace = output.with_suffix(".cg")
            marker = stock_marker if name == "stock" else checked_marker
            cmd = [binary, "-hide_banner", "-nostdin", "-loglevel", "error", "-threads", "1", "-filter_threads", "1",
                   "-f", "rawvideo", "-pix_fmt", pixel, "-video_size", "128x96", "-framerate", "1", "-i", source,
                   "-filter_complex_threads", "1", "-filter_complex", EXPRESSION, "-frames:v", "4", "-pix_fmt", pixel,
                   "-c:v", "rawvideo", "-threads", "1", "-f", "rawvideo", "-y", output]
            result = observe(cmd, trace, marker=marker, check=args.check_only)
            if output.read_bytes() != expected:
                raise ValueError(f"{name} {pixel} differs from the independently transformed and retained rows")
            if not args.check_only and placement == "external":
                calls = lut_calls(trace)
                result["separate_output_calls"] = calls.get("vive_" + root, 0)
                result["inplace_calls"] = calls.get("vive_" + root + "_inplace", 0)
                if (result["separate_output_calls"], result["inplace_calls"]) != (384, 0):
                    raise ValueError(f"{name} {pixel} dispatch: {calls}")
            previous = next((x for x in original if x["role"] == name and x["pixel"] == pixel), None)
            rows.append(dict(role=name, pixel=pixel, placement=placement, marker=marker, frames=4,
                             output_bytes=len(expected), historical_Ir=previous["guest_Ir"] if previous else None, **result))
    return dict(source="source-built", observations=rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    p.add_argument("--stock-sdk", type=Path)
    p.add_argument("--ffmpeg-archive", type=Path)
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--lake", default="lake")
    p.add_argument("--jobs", type=int, default=8)
    p.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    p.add_argument("--cpu", type=int)
    p.add_argument("--comparison", choices=("historical", "shipping", "all"), default="all")
    p.add_argument("--full", action="store_true")
    p.add_argument("--stage-only", action="store_true")
    p.add_argument("--check-only", action="store_true")
    p.add_argument("--controls", type=Path, help="add the two source-built packed/component registered programs from the LUT control study")
    p.add_argument("--select", action="store_true", help="observe the four checked compact procedures under the W35 issuer")
    p.add_argument("--history", action="store_true")
    p.add_argument("--artifacts", type=Path)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.select and args.comparison == "shipping":
        p.error("--select needs the historical W35 issuer")
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.products = args.cache / "lut-root-marks/products"
    args.lake = shutil.which(args.lake) or args.lake
    args.issuers = {k:Path(v).resolve() for k,v in (x.split("=",1) for x in args.issuer)}
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with TemporaryDirectory() as temporary:
        args.artifacts = (args.artifacts or Path(temporary)).resolve()
        args.artifacts.mkdir(parents=True, exist_ok=True)
        result = json.dumps(run(args), indent=2) + "\n"
        if args.out:
            args.out.write_text(result)
        else:
            print(result, end="")


if __name__ == "__main__":
    main()
