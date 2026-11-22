"""Register full-pixel motion estimation in the native MPEG and Snow encoders."""
from pathlib import Path

from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/motion_search"
SEED = HERE / "epzs.vive"
ROOTS = ("mpv_me_limits", "mpv_me_generation", "mpv_me_epzs")
LIBRARY = NativeLibrary(HERE, "vive_mpv_search.h", "mpv_search_adapter.h", "VIVE_MPV_SEARCH_LOCAL",
                        "libvive_mpv_search.a",
                        ((HERE / "limits.vive", ROOTS[:1], ()),
                         (SEED, ROOTS[1:], (SEED, HERE / "candidate.vive"))))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-search", "mpegvideo/motion_search/ffmpeg.patch", "libavcodec/motion_est", ROOTS,
                  library, ("--enable-encoder=mpeg1video,mpeg2video,mpeg4,h261,h263,h263p,snow",),
                  co_compiled=(("libavcodec/motion_est", LIBRARY),))
