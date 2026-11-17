"""Register MPEG motion-vector code-range selection and repairs."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/vector_coding"
ROOTS = ("mpv_me_fcode", "mpv_me_fix_four", "mpv_me_fix_long")
LIBRARY = NativeLibrary(HERE, "vive_mpv_me_vectors.h", "mpv_me_vectors_adapter.h",
                        "VIVE_MPV_ME_VECTORS_LOCAL", "libvive_mpv_me_vectors.a",
                        ((HERE / "vectors.vive", ROOTS, ()),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-me-vectors", "mpegvideo/vector_coding/ffmpeg.patch", "libavcodec/motion_est",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video,mpeg4,h263,h263p",))
