"""Register scan table construction and the shared MPEG/H.263 unquantizers."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpeg12/quant"
ROOTS = ("mpv_scan_table", "mpv_inverse_quant", "mpv_h263_quant")
LIBRARY = NativeLibrary(HERE, "vive_mpv_quant.h", "mpv_quant_adapter.h", "VIVE_MPV_QUANT_LOCAL",
                        "libvive_mpv_quant.a", ((HERE / "inverse.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-quant", "mpeg12/quant/ffmpeg.patch", "libavcodec/mpegvideo_unquantize",
                  ROOTS, library, ("--enable-decoder=mpeg1video,mpeg2video",
                                   "--enable-encoder=mpeg1video,mpeg2video",
                                   "--enable-parser=mpegvideo", "--enable-demuxer=mpegvideo",
                                   "--enable-muxer=mpeg1video,mpeg2video"))
