"""Build the pinned stock and optional checked FLAC decoder executables."""
import argparse
import os
import shutil
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
REPO = PORT.parents[1]
sys.path.insert(0, str(HERE))
from build import CACHE, prepare
sys.path.insert(0, str(PORT))
from native_exports import export_sources

OUT = CACHE / "flac-wide-callback"
FORMATS = "flac,wav,pcm_s16le,pcm_s24le,pcm_s32le"
CODECS = "flac,pcm_s16le,pcm_s24le,pcm_s32le"
ROOTS = {"flac.vive": ("flac_frame", "flac_decode_body"),
         "flac_decode_header.vive": ("flac_packet_kind", "flac_metadata_bytes",
                                     "flac_decode_streaminfo", "flac_decode_header", "flac_frame_context"),
         "flac_decode_output.vive": ("flac_decode_width", "flac_output_plane"),
         "flac_decode_packet.vive": ("flac_decoder_open", "flac_decoder_receive")}
REGISTERED = (*ROOTS["flac_decode_packet.vive"], "flac_decode_body", "flac_output_plane")


def library(directory, native, cc, vive_root):
    directory.mkdir(exist_ok=True)
    include = directory / "include"
    include.mkdir(exist_ok=True)
    for header in ("flac_vive.h", "flac_frame.h"):
        shutil.copyfile(HERE / header, include / header)
    modules = [(vive_root / "ports/ffmpeg" / filename, names) for filename, names in ROOTS.items()]
    objects = []
    controller = vive_root / "ports/ffmpeg/flac_decode_packet.vive"
    for source in export_sources(native, directory, modules, grants=("--trust-foreign-module", controller)):
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", vive_root / "core/runtime",
                        "-include", include / "flac_vive.h", "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", directory / "libvive_flac.a", *objects], check=True)


def build(out, archive, mode, native, cc, jobs, vive_root):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    if src.is_symlink() or target.is_symlink():
        raise ValueError(f"Choose an independent output directory for {mode}")
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
             "--disable-ffplay", "--enable-ffmpeg", "--enable-ffprobe", f"--cc={cc}",
             "--enable-protocol=file,pipe", f"--enable-demuxer={FORMATS}", f"--enable-muxer={FORMATS}",
             f"--enable-decoder={CODECS}", f"--enable-encoder={CODECS}", "--enable-parser=flac",
             "--enable-filter=aformat,aresample,anull"]
    if mode == "vive":
        link = out / "link"
        library(link, native, cc, vive_root)
        patch = HERE / "flac.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavcodec/flacdec.c").touch()
        flags += ["--enable-version3", "--enable-libvive-flac", f"--extra-cflags=-I{link / 'include'}",
                  f"--extra-ldflags=-L{link}"]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{jobs}", "ffmpeg", "ffprobe"], cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--vive-root", type=Path, default=REPO, help="Vive checkout containing codec sources and runtime")
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=8)
    args = p.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode,
                    args.native_c.resolve(), args.cc, args.j, args.vive_root.resolve()))
