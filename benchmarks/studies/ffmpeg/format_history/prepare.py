#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Stage and build the historical CAF, AMR and streaming FFprobe registrations."""
import argparse
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(HERE.parent))
import prepare as shared

AMR = "02ec1af23e9de726304d218088eceb2f6ef15925"
AMR_PARSER = "af82be0face86a1bc2c64897b4ad13039ccd408a"
AMR_REVISIONS = {"amr-format": AMR, "amr-format-first": "832b2d6badeb1483bb4dd0719c82af37241e21df",
                 "amr-parser": AMR_PARSER, "amr-parser-first": "4a1887ed9a0967cabea6eb7e5045ac2689d0b0ee"}
AMR_FILES = ["LICENSE", "NOTICE", "ports/ffmpeg/upstream/licenses", "ports/ffmpeg/amr",
             "ports/ffmpeg/bsf/annexb_build.py", "ports/ffmpeg/upstream/build.py",
             "ports/ffmpeg/avutil/local_exports.py", "ports/ffmpeg/avutil/local_exports.h",
             "ports/ffmpeg/native_exports.py", "core/std/ascii_prefix.vive"]
AMR_ISSUER = ["LICENSE", "NOTICE", "core/NativeMain.lean", "core/Vive.lean", "core/Vive", "core/std",
              "core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain", "core/runtime"]
FFMPEG = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"


def extract(repo, revision, paths, dest):
    with tempfile.NamedTemporaryFile(dir=dest.parent, suffix=".tar") as archive:
        subprocess.run(["git", "-C", repo, "archive", "--output", archive.name, revision, *paths], check=True)
        subprocess.run(["tar", "-xf", archive.name, "-C", dest], check=True)


def stage(name, repo, sources):
    sources.mkdir(parents=True, exist_ok=True)
    dest = sources / name
    if (dest / "revision").is_file():
        return dest
    inventory = json.loads((HERE / "sources/profiles.json").read_text())
    with tempfile.TemporaryDirectory(dir=sources, prefix=name + "-") as temporary:
        work = Path(temporary) / "source"
        if name in AMR_REVISIONS:
            work.mkdir()
            revision = AMR_REVISIONS[name]
            inputs = AMR_FILES if name.startswith("amr-format") else [
                "LICENSE", "NOTICE", "ports/ffmpeg/upstream/licenses", "ports/ffmpeg/amr_parser",
                "ports/ffmpeg/amr/frames.vive", "ports/ffmpeg/amr/build.py",
                "ports/ffmpeg/bsf/annexb_build.py", "ports/ffmpeg/upstream/build.py",
                "ports/ffmpeg/avutil/local_exports.py", "ports/ffmpeg/avutil/local_exports.h",
                "ports/ffmpeg/native_exports.py"]
            extract(repo, revision, inputs, work)
        else:
            profile = inventory["profiles"][name]
            revision = profile["revision"]
            base = shared.stage(repo, sources, profile["base_profile"])
            shutil.copytree(base, work)
            if profile["public_files"]:
                extract(repo, inventory["public_base"], profile["public_files"], work)
            env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(work.parent))
            subprocess.run(["git", "apply", "--whitespace=nowarn", HERE / "sources" / (name + ".patch")],
                           cwd=work, env=env, check=True)
        (work / "revision").write_text(revision + "\n")
        work.rename(dest)
    return dest


def build(name, args):
    source = args.sources / name
    port = source / "ports/ffmpeg"
    target = args.cache / "historical" / name
    target.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, CC=args.cc)
    if name == "probe-stream":
        for profile in ("probe-after", name):
            staged = args.sources / profile
            output = args.cache / "historical" / profile
            if not (output / "vive-ffprobe").is_file():
                subprocess.run([sys.executable, staged / "ports/ffmpeg/probe/build.py",
                                "--native-c", args.native_c, "--out", output], env=env, check=True)
        shared.build_probe_reference(args)
        return
    if name == "caf-variants":
        for arm in ("stock", "vive"):
            if not (target / arm / "ffprobe").is_file():
                subprocess.run([sys.executable, port / "caf/build.py", "--mode", arm, "--out", target,
                                "--archive", args.archive, "--compiler", args.native_c,
                                "--runtime", args.core_tools / "runtime", "--cc", args.cc, "-j", str(args.jobs)],
                               env=env, check=True)
        # Use the original client and FFprobe link recipe, including the registration's static archives.
        sys.path.insert(0, str(port / "caf"))
        from index_check import client
        for arm in ("stock", "vive"):
            client(target / arm, target / (arm + "-api"), cc=args.cc)
        sys.path.insert(0, str(HERE))
        from caf_copy import build as copy_control
        copy_control(target, port / "caf", args.native_c, args.core_tools / "runtime", args.cc)
        return
    is_format = name.startswith("amr-format")
    roles = (("external",) if is_format else ("external", "embedded")) if name.endswith("-first") else (
        "stock", "external", "embedded")
    for arm in roles:
        mode = "stock" if arm == "stock" else "vive"
        output = target / arm
        build_dir = output / mode
        executable = "ffprobe" if is_format else "amr-parser-client"
        if not (build_dir / executable).is_file():
            builder = port / ("amr" if is_format else "amr_parser") / "build.py"
            args_for_arm = [sys.executable, builder, mode, "--out", output, "--archive", args.archive,
                            "--core", args.core_tools, "--native", args.native_c, "--cc", args.cc, "-j", str(args.jobs)]
            if arm == "embedded":
                args_for_arm.append("--local-exports")
            subprocess.run(args_for_arm, env=env, check=True)
        timer = output / "timer"
        unit = HERE / "original" / ("amr_probe.c" if is_format else "amr_parser.c")
        obj = timer.with_suffix(".o")
        subprocess.run([args.cc, "-std=c11", "-O3", "-I", build_dir, "-I", build_dir / "src",
                        "-c", unit, "-o", obj], check=True)
        recipes = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"],
                                         cwd=build_dir, text=True)
        link, = (shlex.split(line) for line in recipes.splitlines() if " -o ffprobe_g " in line)
        link = [arg for arg in link if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        at = link.index("ffprobe_g")
        link[at:at + 1] = [str(timer), str(obj)]
        subprocess.run(link, cwd=build_dir, check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("stage", "compiler", "build"))
    p.add_argument("profiles", nargs="+", choices=("probe-stream", "caf-variants", *AMR_REVISIONS))
    p.add_argument("--sources", type=Path, required=True)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--cache", type=Path)
    p.add_argument("--archive", type=Path)
    p.add_argument("--ffmpeg-source", type=Path)
    p.add_argument("--core-tools", type=Path)
    p.add_argument("--native-c", type=Path)
    p.add_argument("--cc", default="clang")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--lake", default="lake")
    p.add_argument("--issuer-revision", help="Git revision of a supplied Core exporter")
    args = p.parse_args()
    for key in ("sources", "repo", "cache", "archive", "ffmpeg_source", "core_tools", "native_c"):
        value = getattr(args, key)
        if value is not None:
            setattr(args, key, value.resolve())
    for name in args.profiles:
        if args.action == "stage":
            print(stage(name, args.repo, args.sources))
        elif args.action == "compiler":
            if name not in AMR_REVISIONS:
                p.error("build issuer-probe or issuer-f88 with the shared FFmpeg preparation command")
            folder = args.sources / "issuer-amr"
            folder.mkdir(parents=True, exist_ok=True)
            extract(args.repo, AMR, AMR_ISSUER, folder)
            (folder / "revision").write_text(AMR + "\n")
            subprocess.run([args.lake, "build", "nativeC"], cwd=folder / "core", check=True)
        else:
            if not all((args.cache, args.archive, args.core_tools, args.native_c)):
                p.error("build needs --cache, --archive, --core-tools and --native-c")
            build(name, args)
            marker = args.core_tools.parent / "revision"
            issuer = args.issuer_revision or (marker.read_text().strip() if marker.is_file() else
                                               subprocess.check_output(["git", "-C", args.core_tools,
                                                                        "rev-parse", "HEAD"], text=True).strip())
            receipt = {"source_revision": (args.sources / name / "revision").read_text().strip(),
                       "ffmpeg_revision": FFMPEG, "issuer_revision": issuer,
                       "c_compiler": subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0]}
            (args.cache / "historical" / name / "build.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
