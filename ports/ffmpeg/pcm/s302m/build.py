"""Build the pinned optional registered SMPTE 302M codec or its pristine stock control."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT / "upstream"))
from build import prepare
sys.path.insert(0, str(PORT))
from reference import CACHE

ENTRIES = ("aes3_header", "aes3_packet_size", "aes3_format", "aes3_pack", "aes3_unpack")


def library(link, compiler, cc, runtime=CORE / "runtime", source=HERE / "aes3.vive"):
    link.mkdir(parents=True, exist_ok=True)
    subprocess.run([compiler, "export-many", source, link, *(v for n in ENTRIES for v in (n, "vive_" + n))],
                   cwd=runtime.parent, check=True)
    objs = []
    for n in ENTRIES:
        obj = link / ("vive_" + n + ".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", obj.with_suffix(".c"), "-o", obj], check=True)
        objs.append(obj)
    subprocess.run(["ar", "rcs", link / "libvive_s302m.a", *objs], check=True)


def build(a, mode):
    out, core = a.out.resolve(), a.core.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, a.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug", "--disable-ffplay",
             "--enable-ffmpeg", "--enable-ffprobe", "--enable-version3", "--cc=" + a.cc, "--enable-protocol=file,pipe",
             "--enable-decoder=s302m,pcm_s16le,pcm_s32le", "--enable-encoder=s302m,pcm_s16le,pcm_s32le",
             "--enable-demuxer=mpegts,pcm_s16le,pcm_s32le", "--enable-muxer=mpegts,pcm_s16le,pcm_s32le",
             "--enable-filter=anull,aresample,aformat"]
    if mode == "vive":
        link = out / "link"
        library(link, core / ".lake/build/bin/nativeC", a.cc, core / "runtime")
        patch = HERE / "s302m.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        flags += ["--enable-libvive-s302m", "--extra-cflags=-I" + str(HERE) +
                  (" -DVIVE_S302M_TESTS" if a.test_hooks else ""), "--extra-ldflags=-L" + str(link)]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", "-j" + str(a.jobs), "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--out", type=Path, default=CACHE / "s302m")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--core", type=Path, default=CORE)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("--test-hooks", action="store_true")
    p.add_argument("-j", "--jobs", type=int, default=6)
    args = p.parse_args()
    for mode in ("stock", "vive") if args.mode == "both" else (args.mode,):
        print(build(args, mode))
