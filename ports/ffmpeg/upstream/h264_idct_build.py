"""Build FFmpeg with an opt-in checked H.264 block and grouped inverse transforms."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parent))
from build import CACHE, REPO, prepare
from native_exports import export_sources, native_order_procedures

OUT = CACHE / "h264-idct-reconstruction"
NAMES = ("h264_idct_add", "h264_idct_dc_add")
BLOCK_NAMES = ("h264_idct_block", "h264_idct_group", "h264_idct_luma_dc", "h264_idct_chroma_dc")
FLAGS = ["--disable-everything", "--disable-autodetect", "--disable-doc", "--disable-debug",
         "--disable-ffplay", "--disable-ffprobe", "--enable-ffmpeg", "--enable-protocol=file,pipe",
         "--enable-decoder=h264", "--enable-parser=h264", "--enable-demuxer=h264",
         "--enable-muxer=rawvideo", "--enable-encoder=rawvideo", "--enable-filter=scale,format,null"]


def library(link, native, cc):
    procedures = native_order_procedures(cc, (*NAMES, *BLOCK_NAMES))
    sources = (("h264_idct.vive", NAMES), ("h264_idct_blocks.vive", BLOCK_NAMES))
    units = export_sources(native, link, [(HERE.parent / file, names) for file, names in sources],
                           procedures=procedures)
    objects = []
    for source in units:
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", REPO / "core/runtime",
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    archive = link / "libvive_h264_idct.a"
    subprocess.run([os.environ.get("AR", "ar"), "rcs", archive, *objects], check=True)
    return archive


def make_h264_decoder(target, jobs, env):
    # FFmpeg's H.274 picture hash uses BswapDSP on big-endian targets. Its
    # H.264-only configuration omits that object from the decoder dependencies.
    config = (target / "config.h").read_text().splitlines()
    deps = ["CONFIG_BSWAPDSP=yes"] if "#define HAVE_BIGENDIAN 1" in config else []
    subprocess.run(["make", f"-j{jobs}", *deps, "ffmpeg"], cwd=target, env=env, check=True)


def build(out, archive, mode, native, cc, jobs):
    out.mkdir(parents=True, exist_ok=True)
    src, target = out / ("src-" + mode), out / mode
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = [*FLAGS, "--cc=" + cc]
    if mode == "vive":
        library(out / "link", native, cc)
        patch = HERE / "h264_idct.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        (src / "libavcodec/h264dsp.c").touch()
        flags.extend(["--enable-version3", "--enable-libvive-h264-idct",
                      f"--extra-cflags=-I{HERE}", f"--extra-ldflags=-L{out / 'link'}"])
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    make_h264_decoder(target, jobs, env)
    return target


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    parser.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    parser.add_argument("--out", type=Path, default=OUT)
    parser.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    parser.add_argument("-j", type=int, default=2)
    args = parser.parse_args()
    for mode in (("stock", "vive") if args.mode == "both" else (args.mode,)):
        print(build(args.out.resolve(), args.archive.resolve(), mode, args.native_c.resolve(), args.cc, args.j))
