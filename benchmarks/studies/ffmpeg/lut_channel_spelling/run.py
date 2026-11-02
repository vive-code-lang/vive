#!/usr/bin/env python3
"""Measure the compact and separately spelled checked packed LUT sources."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(HERE.parent / "board_marked"))
from benchmarks.source_patches import apply_patch
from benchmarks.toolchain_sources import build_issuer, issuer_lock, prepare_core
from benchmarks.studies.ffmpeg.lut_root_marks.run import BASE, FORMATS, core, transform
from lut import program, raw_input, stock_sdk
from marks import lut_calls, observe
from sources import inputs

# Product numbers identify the four original registered source/issuer combinations.
HISTORICAL = (("held-compact", "base", "w35-base"), ("extent-expanded", "extent", "spelling-extent"),
              ("w35-compact", "w35", "w35-w35"), ("w35-expanded", "w35", "spelling-w35"))
SHIPPING = tuple((edition + "-" + form, edition, tag + edition)
                 for edition in ("before", "after")
                 for form, tag in (("compact", "w35-"), ("expanded", "spelling-")))
FILTER = "lutrgb=c0=val+1:c1=val+3:c2=val+7:c3=val+11"


def expanded_source(args, compact, edition):
    target = args.cache / "lut-channel-spelling" / ("unified-source" if edition == "after" else "source")
    with issuer_lock(target):
        if not target.is_dir():
            with TemporaryDirectory(dir=target.parent) as tmp:
                stage = Path(tmp) / "source"
                shutil.copytree(compact, stage, ignore=shutil.ignore_patterns("__pycache__"))
                apply_patch(stage, HERE / "channel-lanes.patch")
                stage.rename(target)
    return target


def sources(args, selected):
    result = {}
    for name, edition, tag in selected:
        compact = inputs(args, "slice", edition)
        source = expanded_source(args, compact, edition) if name.endswith("-expanded") else compact
        if edition == "extent" and edition not in args.issuers:
            compiler = prepare_core(args.repo, args.cache, BASE) if args.stage_only else build_issuer(
                args.repo, args.cache, BASE, args.lake)
        else:
            compiler = args.issuers.get(edition) or core(args, edition)
        result[name] = (source, compiler, tag)
    return result


def run(args):
    original = json.loads((HERE / "original.json").read_text())
    if args.history:
        return dict(source="original", **original)
    groups = {"historical": HISTORICAL, "shipping": SHIPPING, "all": HISTORICAL + SHIPPING}
    roles = sources(args, groups[args.comparison])
    if args.stage_only:
        return dict(sources={r: dict(port=str(s), core=str(c)) for r, (s, c, _) in roles.items()})
    sdk = stock_sdk(args)
    stock = sdk / "ffmpeg_g"
    actors = [("stock", "stock", stock)]
    for role, (source, compiler, tag) in roles.items():
        for placement in (("external", "local") if args.full else ("local",)):
            actors.append((role, placement, program(args, sdk, source, compiler, tag, placement)))
    port = next(iter(roles.values()))[0]
    rows = []
    for pixel in (FORMATS if args.full else ("rgb24",)):
        root, stock_marker, checked_marker, _ = FORMATS[pixel]
        sample = raw_input(stock, port, args.artifacts, pixel)
        expected = transform(sample.read_bytes(), pixel)
        for name, placement, binary in actors:
            output = args.artifacts / f"{pixel}-{name}-{placement}.raw"
            trace = output.with_suffix(".cg")
            marker = stock_marker if placement == "stock" else checked_marker
            cmd = [binary, "-hide_banner", "-nostdin", "-loglevel", "error", "-threads", "1", "-filter_threads", "1",
                   "-f", "rawvideo", "-pix_fmt", pixel, "-video_size", "128x96", "-framerate", "1", "-i", sample,
                   "-vf", FILTER, "-frames:v", "4", "-pix_fmt", pixel, "-c:v", "rawvideo", "-threads", "1",
                   "-f", "rawvideo", "-y", output]
            result = observe(cmd, trace, marker=marker, check=args.check_only)
            if output.read_bytes() != expected:
                raise ValueError(f"{name} {pixel} differs from the complete transformed input")
            if not args.check_only and placement == "external":
                calls = lut_calls(trace)
                result["inplace_calls"] = calls.get("vive_" + root + "_inplace", 0)
                result["separate_output_calls"] = calls.get("vive_" + root, 0)
                if (result["inplace_calls"], result["separate_output_calls"]) != (384, 0):
                    raise ValueError(f"{name} {pixel} dispatch differs from the original unretained graph: {calls}")
            old = original["summary"].get("held-compact" if name == "stock" else name, {})
            rows.append(dict(role=name, placement=placement, pixel=pixel, marker=marker, frames=4,
                             output_bytes=len(expected), historical_Ir=old.get(pixel, {}).get(placement), **result))
    return dict(source="source-built", observations=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--stock-sdk", type=Path)
    parser.add_argument("--ffmpeg-archive", type=Path)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--comparison", choices=("historical", "shipping", "all"), default="all")
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.lake = shutil.which(args.lake) or args.lake
    args.issuers = {k: Path(v).resolve() for k, v in (x.split("=", 1) for x in args.issuer)}
    args.products = args.cache / "lut-root-marks/products"
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with TemporaryDirectory() as tmp:
        args.artifacts = (args.artifacts or Path(tmp)).resolve()
        args.artifacts.mkdir(parents=True, exist_ok=True)
        result = json.dumps(run(args), indent=2) + "\n"
        if args.out:
            args.out.write_text(result)
        else:
            print(result, end="")


if __name__ == "__main__":
    main()
