#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Stage archived FFmpeg receiver sources from public Git and build their real registrations."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OPTION_ISSUER = "e7c2ebc45bfce0c697e5b0c8776ea2830d7d6cf7"
MP3_ISSUER = "c76fe1936fa62cfc2afb73cec57b3ce470f4cc57"
PUBLIC_MOV_ISSUER = "80025b367b1f3878ed755db85d532426eeeb6659"
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def extract(repo, revision, paths, dest):
    with tempfile.NamedTemporaryFile(dir=dest.parent, suffix=".tar") as tar:
        subprocess.run(["git", "-C", repo, "archive", "--output", tar.name, revision, *paths], check=True)
        subprocess.run(["tar", "-xf", tar.name, "-C", dest], check=True)


def stage(profile, repo, sources):
    inventory = json.loads((HERE / "sources/profiles.json").read_text())
    snapshot = inventory["profiles"][profile]
    dest = sources / profile
    if (dest / "revision").is_file():
        return dest
    sources.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=sources, prefix=profile + "-") as temporary:
        work = Path(temporary) / "source"
        work.mkdir()
        extract(repo, inventory["base"], ["LICENSE", "NOTICE", "ports/ffmpeg/upstream/licenses", *snapshot["base_files"]], work)
        env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(work.parent))
        subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "sources" / (profile + ".patch")],
                       cwd=work, env=env, check=True)
        if profile == "ffprobe-options":
            extract(repo, OPTION_ISSUER, ["core/runtime"], work)
        (work / "revision").write_text(snapshot["revision"] + "\n")
        work.rename(dest)
    return dest


def issuer(args):
    if args.profile == "mp3-demux":
        subprocess.run([sys.executable, HERE.parent / "packet_products/build.py", "stage", "h264-external-compiler",
                        "--sources", args.sources, "--repo", args.repo], check=True)
        subprocess.run([args.lake, "build", "nativeC"], cwd=args.sources / "h264-external-compiler/core", check=True)
        return
    source = PUBLIC_MOV_ISSUER if args.profile == "mov-index" else OPTION_ISSUER
    folder = args.sources / ("issuer-mov" if args.profile == "mov-index" else "issuer-options")
    folder.mkdir(parents=True, exist_ok=True)
    paths = ["LICENSE", "NOTICE", "core/NativeMain.lean", "core/Vive.lean", "core/Vive", "core/std",
             "core/runtime", "core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain"]
    if args.profile == "mov-index":
        paths[paths.index("core/std")] = "core/std/structural_keys.vive"
    extract(args.repo, source, paths, folder)
    (folder / "revision").write_text(source + "\n")
    subprocess.run([args.lake, "build", "nativeC"], cwd=folder / "core", check=True)


def compiler_revision(native):
    core = native.parents[3]
    marker = core.parent / "revision"
    return marker.read_text().strip() if marker.is_file() else subprocess.check_output(
        ["git", "-C", core, "rev-parse", "HEAD"], text=True).strip()


def options(args, revision):
    sys.path.insert(0, str(HERE.parent))
    from prepare import build_probe_reference
    source = args.sources / "ffprobe-options"
    target = args.cache / "historical/ffprobe-options"
    target.mkdir(parents=True, exist_ok=True)
    if args.stock_build is None:
        build_probe_reference(args)
    stock = args.stock_build or args.cache / "historical/probe-stock"
    subprocess.run([sys.executable, source / "ports/ffmpeg/fftools/build.py", "--stock-build", stock,
                    "--out", target, "--native-c", args.native_c, "--cc", args.cc, "--tool", "ffprobe"], check=True)
    result = {"ffmpeg_revision": FFMPEG, "implementation": "6333024fb29ee4b4d698bd4c1b0930844a0984f9",
              "study_source": (source / "revision").read_text().strip(), "issuer_revision": revision,
              "c_compiler": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
              "stock_build": str(stock)}
    (target / "build.json").write_text(json.dumps(result, indent=2) + "\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("stage", "compiler", "build"))
    p.add_argument("profile", choices=("ffprobe-options", "mp3-demux", "mov-index"))
    p.add_argument("--sources", required=True, type=Path)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path)
    p.add_argument("--stock-build", type=Path)
    p.add_argument("--ffmpeg-source", type=Path)
    p.add_argument("--archive", type=Path)
    p.add_argument("--native-c", type=Path)
    p.add_argument("--cc", default="clang")
    p.add_argument("--lake", default="lake")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    for key in ("repo", "sources", "cache", "stock_build", "ffmpeg_source", "archive", "native_c"):
        if value := getattr(args, key):
            setattr(args, key, value.resolve())
    if args.action == "stage":
        print(stage(args.profile, args.repo, args.sources))
    elif args.action == "compiler":
        issuer(args)
    else:
        if not args.cache or not args.native_c or not (args.stock_build or args.ffmpeg_source or args.archive):
            p.error("build needs --cache, --native-c and a stock build, FFmpeg source or archive")
        revision = compiler_revision(args.native_c)
        expected = {"mp3-demux": MP3_ISSUER, "mov-index": PUBLIC_MOV_ISSUER, "ffprobe-options": OPTION_ISSUER}[args.profile]
        if revision != expected:
            p.error(f"{args.profile} requires Core issuer {expected}, received {revision}")
        if args.profile == "mp3-demux":
            from build_mp3 import build
            build(args, revision, FFMPEG)
        elif args.profile == "mov-index":
            from build_mov import build
            build(args, revision, FFMPEG)
        else:
            options(args, revision)


if __name__ == "__main__":
    main()
