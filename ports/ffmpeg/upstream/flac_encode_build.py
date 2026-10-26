"""Build isolated stock and checked FLAC encoders from the pinned FFmpeg release."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from build import CACHE, REPO, prepare
from flac_build import CODECS, FORMATS

OUT = CACHE / "flac-wide-encoder-callback"
EXPORTS = [(f"flac_encode_{name}", "flac_encode.vive", f"flac_encode_{name}")
           for name in ("frame", "frame_bits", "frame_mode")]
EXPORTS += [(f"flac_pack{name}", "pcm/linear.vive", f"pcm_{op}") for name, op in
            (("24_le", "pack24_ll"), ("24_be", "pack24_bl"), ("16_be", "16_bl"), ("32_be", "32_bl"))]


def library(link, native, cc, vive_root, external):
    include = link / "include"
    include.mkdir(parents=True, exist_ok=True)
    for header in ("flac_encode_vive.h", "flac_encode_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    archive = link / "libvive_flac_encode.a"
    if external:
        shutil.copyfile(external, archive)
        return
    objects = []
    for name, module, entry in EXPORTS:
        source, obj = link / (name + ".c"), link / (name + ".o")
        with source.open("w") as out:
            subprocess.run([native, "export", vive_root / "ports/ffmpeg" / module, entry, "vive_" + name],
                           stdout=out, check=True, cwd=vive_root / "core")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", vive_root / "core/runtime",
                        "-include", include / "flac_encode_vive.h", "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", archive, *objects], check=True)


def build(out, archive, mode, native, cc, jobs, vive_root, external):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    if src.is_symlink() or target.is_symlink():
        raise ValueError(f"Choose an independent output directory for {mode}")
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
             "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", f"--cc={cc}",
             "--enable-protocol=file,pipe", f"--enable-demuxer={FORMATS}", f"--enable-muxer={FORMATS}",
             f"--enable-decoder={CODECS}", f"--enable-encoder={CODECS}", "--enable-parser=flac",
             "--enable-filter=aformat,aresample,anull"]
    if mode == "vive":
        link = out / "link"
        library(link, native, cc, vive_root, external)
        patch = HERE / "flac_encode.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavcodec/flacenc.c").touch()
        flags += ["--enable-version3", "--enable-libvive-flac-encode",
                  f"--extra-cflags=-I{link / 'include'}", f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--vive-root", type=Path, default=REPO)
    p.add_argument("--library", type=Path, help="link a separately supplied archive instead of generating one")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=6)
    args = p.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode, args.native_c.resolve(),
                    args.cc, args.j, args.vive_root.resolve(), args.library))
