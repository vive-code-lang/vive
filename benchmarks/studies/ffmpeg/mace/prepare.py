#!/usr/bin/env python3
"""Build the original registered MACE decoders and matched Core issuer controls."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
STUDY = json.loads((HERE / "study.json").read_text())
PORT_PATHS = ["ports/ffmpeg/mace", "ports/ffmpeg/bsf/annexb_build.py", "ports/ffmpeg/upstream/build.py",
              "ports/ffmpeg/upstream/avclient.py", "ports/ffmpeg/avutil/local_exports.py", "ports/ffmpeg/avutil/local_exports.h",
              "ports/ffmpeg/native_exports.py", "core/std/byte_io.vive"]
CORE_PATHS = ["core/Vive", "core/Vive.lean", "core/NativeMain.lean", "core/lakefile.toml",
              "core/lean-toolchain", "core/lake-manifest.json", "core/std/structural_keys.vive", "core/runtime"]


def source(repo, revision, paths, dest):
    if (dest / "revision").is_file():
        return
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as temporary:
        root = Path(temporary)
        archive = root / "source.tar"
        tree = root / "source"
        tree.mkdir()
        subprocess.run(["git", "-C", repo, "archive", "--output", archive, revision,
                        "LICENSE", "NOTICE", *paths], check=True)
        subprocess.run(["tar", "-xf", archive, "-C", tree], check=True)
        (tree / "revision").write_text(revision+"\n")
        tree.rename(dest)


def download(url, target):
    if target.is_file():
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = target.with_name(target.name + ".part")
    urllib.request.urlretrieve(url, temporary)
    temporary.replace(target)


def core(args, arm):
    provided = getattr(args, arm + "_core")
    if provided:
        return provided.resolve()
    tree = args.work / "sources" / ("compiler-" + arm)
    source(args.repo, STUDY[arm], CORE_PATHS, tree)
    root = tree / "core"
    if not (root / ".lake/build/bin/nativeC").is_file():
        subprocess.run([args.lake, "build", "nativeC"], cwd=root, check=True)
    return root


def build_sdk(args, port, issuer, sdk, arm):
    out = args.work / "products" / sdk
    target = out / arm
    if (target / "ffmpeg").exists() and (target / "ffprobe").exists():
        return
    out.mkdir(parents=True, exist_ok=True)
    if sdk == "official":
        destination = out / ("src-" + arm)
        if not destination.exists():
            with tempfile.TemporaryDirectory(dir=out) as temporary:
                subprocess.run(["tar", "-xf", args.release_archive, "-C", temporary], check=True)
                (Path(temporary) / ("ffmpeg-"+STUDY["release"])).rename(destination)
    command = [sys.executable, "-I", port/"ports/ffmpeg/mace/build.py", arm, "--out", out, "--core", issuer,
               "--cc", args.cc, "-j", str(args.jobs), "--archive", args.git_archive]
    if sdk == "git" and arm == "vive":
        command.append("--local-exports")
    with (out / (arm+"-build.log")).open("wb") as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)


def matched_inputs(port, work):
    tree = work / "matched-source"
    module = tree / "ports/ffmpeg/mace/decode.vive"
    if module.is_file():
        return module
    for rel in ("ports/ffmpeg/mace/decode.vive", "core/std/byte_io.vive"):
        path = tree / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        lines = (port/rel).read_text().splitlines(keepends=True)
        path.write_text("".join(line for line in lines if line.strip() != "import storage"))
    return module


def link_matched(args, port, issuer, name):
    out = args.work / "products/matched" / name
    program = out / "ffmpeg"
    if program.exists():
        return
    out.mkdir(parents=True, exist_ok=True)
    module = matched_inputs(port, args.work)
    entry = module
    if name == "before":
        entry = module.parent / "before-entry.vive"
        entry.write_text("import storage\nimport decode.vive\n")
    names = ["mace_channels", "mace_packet", "mace_plane"]
    pairs = [argument for n in names for argument in (n, "vive_"+n)]
    subprocess.run([issuer/".lake/build/bin/nativeC", "export-many", entry, out, *pairs,
                    "--trust-foreign-module", module], cwd=issuer, check=True)
    objects = []
    for n in names:
        unit = out / ("vive_"+n+".c")
        obj = unit.with_suffix(".o")
        subprocess.run([args.cc, "-std=c11", "-O3", "-fPIC", "-I", issuer/"runtime",
                        "-include", port/"ports/ffmpeg/mace/mace.h", "-c", unit, "-o", obj], check=True)
        objects.append(obj)
    archive = out / "libvive_mace.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    build = args.work / "products/official/vive"
    lines = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a", "V=1", "ffmpeg_g"],
                                    cwd=build, text=True).splitlines()
    command, = [shlex.split(line) for line in lines if " -o ffmpeg_g " in line]
    command[command.index("ffmpeg_g")] = str(out/"ffmpeg_g")
    command[command.index("-lvive_mace")] = str(archive)
    subprocess.run(command, cwd=build, check=True)
    subprocess.run(["strip", "-o", program, out/"ffmpeg_g"], check=True)


def prepare(args):
    port = args.work / "sources/port"
    source(args.repo, STUDY["provider"], PORT_PATHS, port)
    if args.sources_only:
        for arm in ["historical", *(["before","after"] if args.study=="all" else [])]:
            source(args.repo, STUDY[arm], CORE_PATHS, args.work/"sources"/("compiler-"+arm))
        return
    for fixture in STUDY["fixtures"]:
        movie = args.samples / "qt-surge-suite" / fixture["file"]
        download(fixture["url"], movie)
        data = movie.read_bytes()
        if len(data) != fixture["bytes"] or hashlib.sha256(data).hexdigest() != fixture["sha256"]:
            raise ValueError(f"FATE fixture differs from the measured input: {movie}")
    download("https://codeload.github.com/FFmpeg/FFmpeg/tar.gz/"+STUDY["ffmpeg"], args.git_archive)
    download("https://ffmpeg.org/releases/ffmpeg-"+STUDY["release"]+".tar.xz", args.release_archive)
    issuer = core(args, "historical")
    sdks = [(sdk, arm) for sdk in ("official","git") for arm in ("stock","vive")]
    with ThreadPoolExecutor(max_workers=args.parallel) as pool:
        list(pool.map(lambda item: build_sdk(args,port,issuer,*item), sdks))
    comparisons = {
        "official": {"stock":"official/stock/ffmpeg", "vive":"official/vive/ffmpeg"},
        "git": {"stock":"git/stock/ffmpeg", "vive":"git/vive/ffmpeg"},
    }
    if args.study=="all":
        for name in ("before","after"):
            link_matched(args,port,core(args,name),name)
        comparisons["unification"] = {"before":"matched/before/ffmpeg","after":"matched/after/ffmpeg"}
    receipt = {"provider":STUDY["provider"], "ffmpeg":STUDY["ffmpeg"], "release":STUDY["release"],
               "issuers":{k:STUDY[k] for k in ("historical","before","after") if k=="historical" or args.study=="all"},
               "samples":str(args.samples), "source":str(port), "comparisons":comparisons,
               "linkage":{"official":"external archive","git":"embedded in libavcodec/mace.o",
                          "unification":"shared official FFmpeg objects, substituted checked archive"},
               "cc":subprocess.check_output([args.cc,"--version"],text=True).splitlines()[0]}
    (args.work/"products/build.json").write_text(json.dumps(receipt,indent=2)+"\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work",type=Path,default=REPO/".research-cache/benchmarks/mace")
    p.add_argument("--repo",type=Path,default=REPO)
    p.add_argument("--samples",type=Path,help="FATE root containing qt-surge-suite")
    p.add_argument("--git-archive",type=Path)
    p.add_argument("--release-archive",type=Path)
    p.add_argument("--historical-core",type=Path)
    p.add_argument("--before-core",type=Path)
    p.add_argument("--after-core",type=Path)
    p.add_argument("--study",choices=["history","all"],default="all")
    p.add_argument("--sources-only",action="store_true")
    p.add_argument("--cc",default="clang")
    p.add_argument("--lake",default="lake")
    p.add_argument("--jobs",type=int,default=8)
    p.add_argument("--parallel",type=int,default=2)
    args = p.parse_args()
    args.repo, args.work = args.repo.resolve(), args.work.resolve()
    args.work.mkdir(parents=True,exist_ok=True)
    args.samples = (args.samples or args.work/"samples").resolve()
    args.git_archive = (args.git_archive or args.work/"n8.1.1.tar.gz").resolve()
    args.release_archive = (args.release_archive or args.work/"ffmpeg-8.1.1.tar.xz").resolve()
    with (args.work/"prepare.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        prepare(args)
    print(args.work / ("sources" if args.sources_only else "products/build.json"))


if __name__ == "__main__":
    main()
