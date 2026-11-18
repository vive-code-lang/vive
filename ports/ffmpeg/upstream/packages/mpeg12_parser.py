"""Register MPEG-1/2 video frame splitting and picture/sequence metadata."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpeg12/parser"
ROOTS = ("mpeg12_frame", "mpeg12_headers")
LIBRARY = NativeLibrary(HERE, "vive_mpeg12_parser.h", "mpeg12_parser_adapter.h", "VIVE_MPEG12_PARSER_LOCAL",
                        "libvive_mpeg12_parser.a", ((HERE / "headers.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpeg12-parser", "mpeg12/parser/ffmpeg.patch", "libavcodec/mpegvideo_parser",
                  ROOTS, library, ("--enable-parser=mpegvideo", "--enable-demuxer=mpegvideo",
                                   "--enable-decoder=mpeg1video,mpeg2video"))
