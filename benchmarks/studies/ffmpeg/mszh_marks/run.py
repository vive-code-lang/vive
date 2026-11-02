#!/usr/bin/env python3
"""Count av_memcpy_backptr inside the registered 32-frame MSZH decoder."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.request import urlretrieve

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(HERE), str(ROOT)]
from prepare import issuer, port, producer_executable
from benchmarks.studies.ffmpeg.board_marked.marks import call_counts, observe, roles
from benchmarks.studies.ffmpeg.mszh.replay import author_media, build_stock
from benchmarks.studies.ffmpeg.reservation_products.upstream import source as extract
from benchmarks.toolchain_sources import issuer_lock

FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def stock(args, root):
    if args.stock_sdk:
        return args.stock_sdk.resolve()
    if not args.ffmpeg_source:
        target = root / "ffmpeg-source"
        with issuer_lock(target):
            if not target.is_dir():
                archive = args.ffmpeg_archive
                if not archive:
                    archive = root / "n8.1.1.tar.gz"
                    urlretrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + FFMPEG, archive)
                extract(archive, target, [])
        args.ffmpeg_source = target
    args.stock_build = None
    with issuer_lock(root / "stock"):
        return build_stock(args, root)


def run(args):
    original = {r["arm"]: r for r in json.loads((HERE / "original.json").read_text())}
    if args.history:
        return list(original.values())
    selected = roles(args.comparison, ["held", "loans"], ["before", "after"])
    sources = {name: (issuer(args, name), port(args, name)) for name in selected}
    if args.stage_only:
        return [dict(role=name, core=str(core), port=str(path)) for name, (core, path) in sources.items()]
    root = args.cache / "mszh-marked/products"
    root.mkdir(parents=True, exist_ok=True)
    sdk = stock(args, root)
    programs = {"stock": sdk / "ffmpeg_g"}
    for name, (core, path) in sources.items():
        dest = root / name
        with issuer_lock(dest):
            if not (dest / "ffmpeg").is_file():
                subprocess.run([sys.executable, "-I", "-S", path / "build.py", "--native-c",
                                producer_executable(core, args.cache, name), "--stock-build", sdk,
                                "--cc", args.cc, "--out", dest], check=True)
        programs[name] = dest / "ffmpeg"
    media = root / "media"
    with issuer_lock(media):
        if not media.is_dir():
            with TemporaryDirectory(dir=root) as temporary:
                stage = Path(temporary) / "media"
                stage.mkdir()
                author_media(stage, sdk, next(iter(sources.values()))[1], args.cc)
                stage.rename(media)
    oracle = (media / "expected.bgr").read_bytes()
    observations = []
    for name, program in programs.items():
        profile = args.artifacts / (name + ".cg")
        command = [program, "-v", "error", "-threads", "1", "-i", media / "normal.avi",
                   "-pix_fmt", "bgr24", "-f", "rawvideo", "-"]
        result = observe(command, profile, marker="av_memcpy_backptr", check=args.check_only, expected=oracle)
        if not args.check_only:
            result["calls"] = call_counts(profile, ("av_memcpy_backptr",))["av_memcpy_backptr"]
        old = original.get("new" if name == "loans" else name, {})
        observations.append(dict(role=name, frames=32, historical_Ir=old.get("ir"), **result))
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks")
    parser.add_argument("--comparison", choices=["all", "historical", "shipping"], default="all")
    parser.add_argument("--issuer", action="append", default=[], metavar="ROLE=CORE")
    parser.add_argument("--stage-only", action="store_true")
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--history", action="store_true")
    parser.add_argument("--stock-sdk", type=Path)
    parser.add_argument("--ffmpeg-source", type=Path)
    parser.add_argument("--ffmpeg-archive", type=Path)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--artifacts", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    args.repo, args.cache = args.repo.resolve(), args.cache.resolve()
    args.lake = shutil.which(args.lake) or args.lake
    args.issuers = {key: Path(value).resolve() for key, value in (s.split("=", 1) for s in args.issuer)}
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    with TemporaryDirectory() as temporary:
        args.artifacts = (args.artifacts or Path(temporary)).resolve()
        args.artifacts.mkdir(parents=True, exist_ok=True)
        observations = run(args)
    text = json.dumps(dict(study="av_memcpy_backptr", observations=observations), indent=2) + "\n"
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
