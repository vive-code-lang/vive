"""Register native MPEG-1/2 video coefficient coding and motion-vector costs."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpeg12/encoder"
ROOTS = ("mpeg12_encode_coeffs", "mpeg12_motion_code", "mpeg12_ac_costs", "mpeg12_search_costs")
LIBRARY = NativeLibrary(HERE, "vive_mpeg12_encoder.h", "mpeg12_encoder_adapter.h", "VIVE_MPEG12_ENCODER_LOCAL",
                        "libvive_mpeg12_encoder.a", ((HERE / "coeff.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpeg12-encoder", "mpeg12/encoder/ffmpeg.patch", "libavcodec/mpeg12enc",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video", "--enable-decoder=mpeg1video,mpeg2video",
                                   "--enable-muxer=mpeg1video,mpeg2video", "--enable-demuxer=mpegvideo"))
