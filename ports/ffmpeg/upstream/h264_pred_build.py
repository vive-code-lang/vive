"""Build the FFmpeg decoders that share the H.264 spatial prediction table."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parent))
from build import CACHE, REPO, prepare
from h264_idct_build import FLAGS, make_h264_decoder
from native_exports import export_sources, native_order_procedures
OUT = CACHE / "h264-pred-spatial"
H264_ENTRIES = ("h264_pred_square", "h264_pred_direction4", "h264_pred_chroma", "h264_pred_luma8",
                "h264_pred_add", "h264_pred_add_group")
ENTRIES = (*H264_ENTRIES, "h264_pred_codec")


def library(link, native, cc):
    units = export_sources(native, link, [(HERE.parent / "h264_pred.vive", H264_ENTRIES),
                                          (HERE.parent / "h26x/prediction/codecs.vive", ("h264_pred_codec",))],
                           procedures=native_order_procedures(cc, H264_ENTRIES))
    objects = []
    for source in units:
        obj = source.with_suffix(".o")
        subprocess.run([cc, "-O3", "-std=c11", "-fPIC", "-I", REPO / "core/runtime",
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    archive = link / "libvive_h264_pred.a"
    subprocess.run([os.environ.get("AR", "ar"), "rcs", archive, *objects], check=True)
    return archive


def build(out, archive, native, cc, jobs, mode="vive", all_consumers=False):
    out.mkdir(parents=True, exist_ok=True)
    src, target, link = out / ("src-" + mode), out / mode, out / "link"
    prepare(src, archive)
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    flags = [*FLAGS, "--cc=" + cc]
    if all_consumers:
        flags.extend(["--enable-encoder=pcm_s16le", "--enable-decoder=svq3,rv30,rv40,vp7,vp8", "--enable-parser=rv34,vp8",
                      "--enable-demuxer=mov,avi,rm,ivf,matroska,mpegts", "--enable-zlib",
                      "--enable-muxer=framecrc,framemd5", "--enable-bsf=extract_extradata"])
    if mode == "vive":
        patch = HERE / "h264_pred.patch"
        if subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src,
                          env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", patch], cwd=src, env=env, check=True)
        library(link, native, cc)
        (src / "libavcodec/h264pred.c").touch()
        flags.extend(["--enable-version3", "--enable-libvive-h264-pred", f"--extra-cflags=-I{HERE}",
                      f"--extra-ldflags=-L{link}"])
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    make_h264_decoder(target, jobs, env)
    return target

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", nargs="?", default="vive", choices=("stock", "vive"))
    p.add_argument("--all-consumers", action="store_true", help="enable SVQ3, RV30, RV40, VP7 and VP8 FATE inputs")
    p.add_argument("--out", type=Path, default=OUT)
    p.add_argument("--archive", type=Path, default=CACHE / "n8.1.1.tar.gz")
    p.add_argument("--native-c", type=Path, default=REPO / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    p.add_argument("-j", type=int, default=2)
    args = p.parse_args()
    print(build(args.out.resolve(), args.archive.resolve(), args.native_c.resolve(), args.cc, args.j,
                args.mode, args.all_consumers))
