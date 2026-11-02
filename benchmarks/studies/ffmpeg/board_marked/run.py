#!/usr/bin/env python3
"""Reissue the board's Matroska decimal, multiview Sobel and registered LUT instructions."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(ROOT)]
import lut
import rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=["decimal", "sobel", "lut"])
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE",
                        help="use an already built issuer directory for this named role")
    parser.add_argument("--comparison", choices=["historical", "shipping", "all"], default="all")
    parser.add_argument("--full", action="store_true", help="run every original input, treatment and repeat")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--history", action="store_true", help="read the original observations without new processes")
    parser.add_argument("--stock-sdk", type=Path, help="configured FFmpeg 8.1.1 Git build with ffmpeg_g and make recipes")
    parser.add_argument("--ffmpeg-archive", type=Path)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--gcc", default="gcc-13")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    originals = json.loads((HERE / "original.json").read_text())[args.study]
    if args.history:
        result = dict(study=args.study, mode="original observations", observations=originals)
    else:
        args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
        args.products = args.cache / "board-marked/products"
        args.issuers = {k: Path(v).resolve() for k, v in (s.split("=", 1) for s in args.issuer)}
        args.stock_sdk = args.stock_sdk.resolve() if args.stock_sdk else None
        args.stock = args.stock_sdk / "ffmpeg_g" if args.stock_sdk else None
        args.lake = shutil.which(args.lake) or args.lake
        # A configured SDK may name clang without a version. Use the selected C toolchain for its make recipes.
        if compiler := shutil.which(args.cc):
            os.environ["PATH"] = str(Path(compiler).parent) + os.pathsep + os.environ["PATH"]
        if args.cpu is not None:
            os.sched_setaffinity(0, {args.cpu})
        with TemporaryDirectory() as temporary:
            args.artifacts = (args.artifacts or Path(temporary)).resolve()
            args.artifacts.mkdir(parents=True, exist_ok=True)
            fn = {"decimal": rows.decimal, "sobel": rows.sobel, "lut": lut.run}[args.study]
            result = dict(study=args.study, mode="source" if args.stage_only else "output" if args.check_only else "instructions",
                          comparison=args.comparison, full=args.full, observations=fn(args, originals))
    text = json.dumps(result, indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
