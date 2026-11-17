"""Build matched stock and Vive FFmpeg 8.1.1 H.264/HEVC NAL parsers."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import CACHE, REPO, prepare

OUT = CACHE / "vive-h264-nal-substitution"
NAMES = ("h264_nal_next", "h264_nal_length", "h264_nal_plan", "h264_nal_unpack",
         "h264_nal_bits", "h264_nal_materialize")
FLAGS = [
    "--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
    "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", "--enable-protocol=file,pipe",
    "--enable-decoder=h264,hevc", "--enable-parser=h264,hevc", "--enable-demuxer=h264,hevc,mov",
    "--enable-muxer=rawvideo,framemd5,framecrc", "--enable-encoder=rawvideo", "--enable-filter=scale,format,null",
]


def library(link, native, cc, source_file=HERE.parent/"h264_nal.vive"):
    link.mkdir(exist_ok=True)
    objects = []
    policy = HERE.parent / "h26x/nal_payload/materialize.vive"
    for name in NAMES:
        module, grants = (policy, ["--trust-foreign-module", policy]) if name == "h264_nal_materialize" else (source_file, [])
        source, obj = link / f"{name}.c", link / f"{name}.o"
        with source.open("w") as f:
            subprocess.run([native, "export", module, name,
                            "vive_"+name, *grants], stdout=f, check=True)
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", REPO/"core/runtime",
                        "-include", HERE/"h264_nal.h", "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", link/"libvive_nal.a", *objects], check=True)


def build(out, archive, mode, native, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out/("src-"+mode), out/mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = [*FLAGS, "--cc="+cc]
    if mode == "vive":
        link = out/"link"
        library(link, native, cc)
        patch = HERE/"h264_nal.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src/"libavcodec/h2645_parse.c").touch()
        flags.extend(["--enable-version3", "--enable-libvive-nal", f"--extra-cflags=-I{HERE}",
                      f"--extra-ldflags=-L{link}"])
    subprocess.run([src/"configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--archive", type=Path, default=CACHE/"n8.1.1.tar.gz")
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--native-c", type=Path, default=REPO/"core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=6)
    args = p.parse_args()
    for mode in (("stock","vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode,
                    args.native_c.resolve(), args.cc, args.j))

