from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mlp" / "format"
ROOTS = ("mlp_format_probe", "mlp_format_header")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "mlp_format_exports.h"
    copyfile(HERE / header, out / header)
    copyfile(HERE / "registered.h", out / "mlp_format_registered.h")
    source = HERE / "read.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_mlp_format.a",
                           ((source, ROOTS, (source,)),))


package = Package("mlp-format", "mlp/format/ffmpeg.patch", "libavformat/mlpdec", ROOTS, library,
                  ("--enable-demuxer=mlp,truehd", "--enable-parser=mlp",
                   "--enable-decoder=mlp,truehd", "--enable-encoder=pcm_s16le,pcm_s24le",
                   "--enable-muxer=pcm_s16le,pcm_s24le,crc,framecrc", "--enable-filter=aresample"))
