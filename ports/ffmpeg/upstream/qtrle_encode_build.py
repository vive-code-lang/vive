"""Build pinned FFmpeg with checked QTRLE encoding and decoding."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import CACHE, REPO, prepare
from qtrle_build import FLAGS, build as decoder_build, library as decoder_library

OUT = CACHE / "qtrle-encode-managed"


def library(directory, native, cc):
    decoder_library(directory, native, cc)
    objects = []
    for module, names in (("qtrle_encode", ("qtrle_encode_sizes", "qtrle_encode")),
                          ("qtrle_encode_history", ("qtrle_history_new", "qtrle_history_update", "qtrle_history_close"))):
        origin = HERE.parent/(module+".vive")
        trust = ["--trust-foreign-module", origin] if module == "qtrle_encode_history" else []
        for name in names:
            source, obj = directory/(name+".c"), directory/(name+".o")
            with source.open("w") as out:
                subprocess.run([native, "export", origin, name, "vive_"+name, *trust], stdout=out, check=True)
            subprocess.run([cc, "-O3", "-fPIC", "-std=c11", "-I", REPO/"core/runtime",
                            "-include", HERE/"qtrle_encode_vive.h", "-c", source, "-o", obj], check=True)
            objects.append(obj)
    subprocess.run(["ar", "rcs", directory/"libvive_qtrle.a", *objects], check=True)


def build(out, archive, mode, native, cc, jobs):
    if mode == "stock":
        return decoder_build(out, archive, mode, native, cc, jobs)
    out.mkdir(parents=True, exist_ok=True)
    src, target, link = out/"src-vive", out/"vive", out/"link"
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    library(link, native, cc)
    for name in ("qtrle", "qtrle_encode"):
        patch = HERE/(name+".patch")
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
    for filename in ("qtrle.c", "qtrleenc.c"):
        (src/"libavcodec"/filename).touch()
    subprocess.run([src/"configure", *FLAGS, "--cc="+cc, "--enable-version3", "--enable-libvive-qtrle",
                    "--extra-cflags=-I"+str(HERE), "--extra-ldflags=-L"+str(link)], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--archive", type=Path, default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--native-c", type=Path, default=REPO/"core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("-j", type=int, default=6)
    args = p.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode, args.native_c.resolve(), args.cc, args.j))
