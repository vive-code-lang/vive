#!/usr/bin/env python3
"""Restore the original WAVE INFO sources, issue the standalone programs and compile their allocator probes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FFMPEG = HERE.parents[2]
ROOT = FFMPEG.parents[2]
sys.path[:0] = [str(ROOT), str(FFMPEG)]
from benchmarks.studies.ffmpeg.prepare import stage_snapshot
from reservation_products.filters.build import GIT, retrieve
from reservation_products.prepare import issuer_lock
from reservation_products.sdk import configured
from wave_pipeline.prepare import CONFIGURE

VOLUME = FFMPEG / "wave_pipeline"
SRT = FFMPEG / "authoring/release_source/srt"


def stage(repo, cache):
    spec = json.loads((HERE / "source.json").read_text())
    prior = json.loads((VOLUME / "provider.json").read_text())
    snapshot = {"revision":spec["revision"], "files":prior["files"] + spec["additional_files"],
                "git_files":spec["git_files"]}
    sources = cache / "sources"
    provider = stage_snapshot(repo, sources, "provider", spec["base"], snapshot,
                              patches=(VOLUME / "provider.patch", HERE / "provider.patch"))
    issuer = sources / "issuer"
    with issuer_lock(issuer):
        if not (issuer / "revision").is_file():
            with tempfile.TemporaryDirectory(dir=sources) as temporary:
                staged = Path(temporary) / "issuer"
                subprocess.run([sys.executable, SRT / "stage.py", "--repo", repo, "--issuer-only",
                                "--output", staged], check=True)
                if issuer.exists():
                    issuer.rename(Path(temporary) / "incomplete")
                staged.rename(issuer)
    return provider, issuer / "core"


def stock_program(args, cache):
    target = cache / "stock/ffmpeg"
    if target.is_file():
        return target
    if args.stock:
        program = args.stock.resolve()
    else:
        archive = args.ffmpeg_archive or cache / "n8.1.1.tar.gz"
        retrieve(GIT, archive)
        flags = [flag for flag in CONFIGURE if not flag.startswith("--cc=")]
        _, sdk = configured(cache / "stock-sdk", archive, "clang-18", flags, args.jobs)
        program = sdk / "ffmpeg"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.symlink_to(program)
    return target


def build(provider, compiler, out, cc, sanitize):
    flags = ["-fsanitize=address,undefined","-fno-sanitize-recover=all","-fno-omit-frame-pointer"] if sanitize else []
    subprocess.run([sys.executable, provider / "ports/ffmpeg/build.py", "--native-c", compiler,
                    "--cc", cc, "--out", out, *(["--sanitize"] if sanitize else [])], check=True)
    subprocess.run([cc, "-std=c11", "-O2", *flags, "-I", provider / "core/runtime", "-I", out,
                    provider / "ports/ffmpeg/wave/info_alloc.c", "-o", out / "info-alloc"], check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path, required=True)
    p.add_argument("--sources-only", action="store_true")
    p.add_argument("--arm", action="append", choices=("release","san","prior"))
    p.add_argument("--stock", type=Path, help="reuse the matching complete upstream FFmpeg 8.1.1 program")
    p.add_argument("--ffmpeg-archive", type=Path)
    p.add_argument("--native-c", type=Path, help="reuse the source-built e216a76f8 issuer")
    p.add_argument("--prior-app", type=Path, help="reuse the source-built 2e61fd66 standalone comparator")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    cache = args.cache.resolve()
    provider, core = stage(args.repo.resolve(), cache)
    if args.sources_only:
        return
    stock = stock_program(args, cache)
    arms = args.arm or ("release","san","prior")
    compiler = args.native_c.resolve() if args.native_c else core / ".lake/build/bin/nativeC"
    if not args.native_c and any(role != "prior" for role in arms):
        subprocess.run(["lake","build","nativeC"], cwd=core, check=True)
    for role in arms:
        if role == "prior":
            if args.prior_app:
                out = cache / "prior/product"
                out.mkdir(parents=True, exist_ok=True)
                if not (out / "vive-ffmpeg").is_file():
                    (out / "vive-ffmpeg").symlink_to(args.prior_app.resolve())
            elif not (cache / "prior/product/vive-ffmpeg").is_file():
                subprocess.run([sys.executable, VOLUME / "prepare.py", "--repo", args.repo, "--cache", cache / "prior",
                                "--stock", stock, "--jobs", str(args.jobs)], check=True)
        elif not (cache / role / "info-alloc").is_file():
            build(provider, compiler, cache / role, "gcc-13" if role == "san" else "clang-18", role == "san")


if __name__ == "__main__":
    main()
