"""Build the pinned FFmpeg registry with stock or checked linear PCM callbacks."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT / "upstream"))
from build import prepare
sys.path.insert(0, str(PORT))
from reference import CACHE

PACKED = ["s8", "u8", *(sign + str(bits) + endian for bits in (16, 24, 32)
                           for sign in ("s", "u") for endian in ("le", "be")),
          *(kind + endian for kind in ("s64", "f32", "f64") for endian in ("le", "be"))]
PLANAR = ["s8_planar", "s16le_planar", "s16be_planar", "s24le_planar", "s32le_planar"]
MAPS = ["pcm_u8", *("pcm_" + kind + "_" + order for kind in ("16", "32", "64", "unpack24", "pack24")
                     for order in ("ll", "lb", "bl", "bb"))]


def library(directory, compiler, cc, runtime=CORE / "runtime", source=HERE / "linear.vive"):
    directory.mkdir(parents=True, exist_ok=True)
    objs = []
    for name in MAPS:
        c, obj = directory / (name + ".c"), directory / (name + ".o")
        with c.open("w") as out:
            subprocess.run([compiler, "export", source, name, "vive_" + name],
                           stdout=out, cwd=runtime.parent, check=True)
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", c, "-o", obj], check=True)
        objs.append(obj)
    subprocess.run(["ar", "rcs", directory / "libvive_linear_pcm.a", *objs], check=True)


def build(args, mode):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, args.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    codecs = ",".join("pcm_" + x for x in PACKED + PLANAR)
    wire = ",".join("pcm_" + x for x in PACKED)
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug", "--disable-ffplay",
             "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe", "--enable-filter=aformat,anull,aresample",
             "--enable-encoder=" + codecs, "--enable-decoder=" + codecs,
             "--enable-muxer=" + wire, "--enable-demuxer=" + wire, "--enable-version3", "--cc=" + args.cc]
    if mode == "vive":
        archive = out / "link"
        library(archive, args.native_c.resolve(), args.cc, args.runtime.resolve())
        patch = HERE / "linear-pcm.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        cflags = "-I" + str(HERE)
        if args.test_hooks:
            cflags += " -DVIVE_LINEAR_PCM_TESTS"
        flags += ["--enable-libvive-linear-pcm", "--extra-cflags=" + cflags, "--extra-ldflags=-L" + str(archive)]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(args.jobs), "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--out", type=Path, default=CACHE / "linear-pcm")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    p.add_argument("--runtime", type=Path, default=CORE / "runtime")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--test-hooks", action="store_true")
    p.add_argument("-j", "--jobs", type=int, default=min(os.cpu_count() or 1, 8))
    args = p.parse_args()
    for mode in ("stock", "vive") if args.mode == "both" else (args.mode,):
        print(build(args, mode))
