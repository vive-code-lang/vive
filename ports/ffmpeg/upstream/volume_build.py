"""Build the pinned FFmpeg volume filter, stock or with checked S16 scaling."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(HERE))
from build import CACHE, prepare

OUT = CACHE / "vive-volume-substitution"
BASE = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
        "--disable-ffprobe", "--disable-ffplay", "--enable-ffmpeg", "--enable-protocol=file,pipe",
        "--enable-demuxer=pcm_s16le,wav", "--enable-muxer=pcm_s16le,wav,framecrc",
        "--enable-decoder=pcm_s16le", "--enable-encoder=pcm_s16le",
        "--enable-filter=volume,aformat,aresample,asetnsamples,ashowinfo,asplit,anull"]


def library(link, compiler, cc, volume_source):
    link.mkdir(exist_ok=True)
    with (link / "volume.c").open("w") as stream:
        subprocess.run([compiler, "export", volume_source, "volume_s16le", "vive_volume_s16le"],
                       stdout=stream, check=True)
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", CORE / "runtime", "-c", link / "volume.c",
                    "-o", link / "volume.o"], check=True)
    subprocess.run(["ar", "rcs", link / "libvive_volume.a", link / "volume.o"], check=True)


def build(out, archive, mode, compiler, cc, jobs, volume_source, fate=False):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = {**os.environ, "GIT_CEILING_DIRECTORIES": str(out)}
    flags = list(BASE)
    if fate:
        flags += ["--enable-filter=aperms", "--enable-encoder=rawvideo", "--enable-protocol=md5"]
    if mode == "vive":
        link = out / "link"
        library(link, compiler, cc, volume_source)
        patch = HERE / "volume.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavfilter/af_volume.c").touch()
        flags += ["--enable-version3", "--enable-libvive-volume", f"--extra-cflags=-I{HERE}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg"], cwd=target, env=env, check=True)
    return target / "ffmpeg"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    parser.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--volume-source", type=Path, default=PORT / "volume.vive",
                        help="select a captured source revision for a matched comparison")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("-j", type=int, default=8)
    parser.add_argument("--fate", action="store_true", help="enable the aperms filter used by upstream FATE")
    opts = parser.parse_args()
    for mode in (("stock", "vive") if opts.mode == "both" else [opts.mode]):
        print(build(opts.out.resolve(), opts.archive.resolve(), mode, opts.native_c.resolve(),
                    opts.cc, opts.j, opts.volume_source.resolve(), opts.fate))
