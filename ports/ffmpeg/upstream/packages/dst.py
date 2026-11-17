"""Registered Direct Stream Transfer decoder feeding the shared DSD filter."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package


HERE = Path(__file__).resolve().parents[2] / "dst"
ROOTS = ("dst_open", "dst_receive", "dst_payload")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "dst_exports.h", out / "dst_exports.h")
    copyfile(HERE / "host.h", out / "dst_registered.h")
    source = HERE / "decoder.vive"
    return archive_exports(out, native, runtime, cc, "dst_exports.h", "libvive_dst.a",
                           [(source, ("dst_count", *ROOTS), (source,))])


package = Package("dst", "dst/ffmpeg.patch", "libavcodec/dstdec", ROOTS, library,
                  ("--enable-decoder=dst,dsd_msbf", "--enable-demuxer=dsf,iff", "--enable-filter=aresample",
                   "--enable-encoder=pcm_s16le,pcm_f32le", "--enable-muxer=pcm_s16le,pcm_f32le"))
