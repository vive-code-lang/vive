"""Build the two historical registered FFprobe editions from their public source recovery."""
import argparse
import fcntl
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path[:0] = [str(ROOT), str(HERE.parent)]
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from reservation_products.filters.build import retrieve

SPEC = json.loads((HERE / "sources.json").read_text())


def options(parser):
    parser.add_argument("--cache", type=Path, default=ROOT / ".research-cache/benchmarks/raw-pcm-format")
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--core", type=Path, help="prepared original e216a76f8 Core directory")
    parser.add_argument("--archive", type=Path, help="upstream codeload archive for FFmpeg 239f2c733")
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--jobs", type=int, default=4)


def source(repo, cache, edition):
    row = SPEC["editions"][edition]
    return stage_snapshot(repo, cache / "source", edition, SPEC["base"],
                          {"revision": row["revision"], "files": SPEC["stage_files"]},
                          patches=[HERE / patch for patch in row["patches"]])


def products(args):
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    target = cache / "products" / args.edition
    with (cache / "build.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if all((target / role / "ffprobe").is_file() for role in ("stock", "vive")):
            return target
        stage = source(args.repo, cache, args.edition)
        core = args.core.resolve() if args.core else cache / "issuer/core"
        if not args.core:
            if not (core / "lakefile.toml").is_file():
                subprocess.run([sys.executable, HERE.parent / "authoring/release_source/srt/stage.py",
                                "--repo", args.repo, "--output", core.parent, "--issuer-only"], check=True)
            if not (core / ".lake/build/bin/nativeC").is_file():
                subprocess.run([args.lake, "build", "nativeC"], cwd=core, check=True)
        archive = args.archive or retrieve("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/" + SPEC["upstream"],
                                           cache / "upstream/ffmpeg.tar.gz")
        builder = stage / "ports/ffmpeg/pcm/format/build.py"
        for role in ("stock", "vive"):
            if (target / role / "ffprobe").is_file():
                continue
            command = [sys.executable, "-I", "-S", "-B", builder, "--mode", role, "--out", target,
                       "--core", core, "--archive", archive, "--cc", args.cc, "-j", str(args.jobs)]
            if role == "vive" and SPEC["editions"][args.edition]["with_header"]:
                command.append("--with-header")
            subprocess.run(command, check=True)
    return target


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edition", choices=SPEC["editions"])
    parser.add_argument("--stage-only", action="store_true")
    options(parser)
    args = parser.parse_args()
    print(source(args.repo, args.cache.resolve(), args.edition) if args.stage_only else products(args))
