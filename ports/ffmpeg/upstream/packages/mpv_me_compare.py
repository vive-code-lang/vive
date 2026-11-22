"""Register motion-compensated prediction and distortion in MPEG video encoders."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/comparison"
SOURCE = HERE / "prediction.vive"
ROOTS = ("mpv_me_flags", "mpv_me_compare", "mpv_me_direct")
LIBRARY = NativeLibrary(HERE, "vive_mpv_me_compare.h", "mpv_me_compare_adapter.h",
                        "VIVE_MPV_ME_COMPARE_LOCAL", "libvive_mpv_me_compare.a",
                        ((SOURCE, ROOTS, (SOURCE,)),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-me-compare", "mpegvideo/comparison/ffmpeg.patch", "libavcodec/motion_est",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video,mpeg4,h261,h263,h263p,snow",),
                  co_compiled=(("libavcodec/motion_est", LIBRARY),))
