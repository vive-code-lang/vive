"""Build the pinned FFmpeg IMA WAV decoder, with or without checked planar 4-bit blocks."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
REPO = PORT.parents[1]
sys.path.insert(0, str(HERE))
from build import CACHE, prepare

OUT = CACHE / "vive-ima-substitution"
CODECS = "adpcm_ima_wav,pcm_s16le"


def library(directory, native, cc):
    directory.mkdir(exist_ok=True)
    source, obj = directory / "plane.c", directory / "plane.o"
    with source.open("w") as f:
        subprocess.run([native, "export", PORT / "adpcm_ima.vive", "decode_ima_wav_plane",
                        "vive_decode_ima_wav_plane"], stdout=f, check=True)
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", REPO / "core/runtime",
                    "-c", source, "-o", obj], check=True)
    subprocess.run(["ar", "rcs", directory / "libvive_ima.a", obj], check=True)


def build(out, archive, mode, native, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
             "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", f"--cc={cc}",
             "--enable-protocol=file,pipe", "--enable-demuxer=wav,mov,pcm_s16le",
             "--enable-muxer=wav,pcm_s16le", f"--enable-decoder={CODECS}",
             f"--enable-encoder={CODECS}", "--enable-filter=aformat,aresample,anull"]
    if mode == "vive":
        link = out / "link"
        library(link, native, cc)
        patch = HERE / "ima.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavcodec/adpcm.c").touch()
        flags += ["--enable-version3", "--enable-libvive-ima", f"--extra-cflags=-I{HERE}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=8)
    args = p.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode,
                    args.native_c.resolve(), args.cc, args.j))
