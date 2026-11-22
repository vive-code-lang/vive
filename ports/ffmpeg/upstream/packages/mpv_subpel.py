"""Register fractional-vector search and motion-vector scoring in MPEG encoders."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/subpel_search"
METRIC = HERE / "metric.vive"
ROOTS = ("me_sub_mode", "mpv_me_factor", "mpv_me_mb_score", "mpv_me_refine")
LIBRARY = NativeLibrary(HERE, "vive_mpv_subpel.h", "mpv_subpel_adapter.h", "VIVE_MPV_SUBPEL_LOCAL",
                        "libvive_mpv_subpel.a", ((METRIC, ROOTS[:3], (METRIC,)),
                                                (HERE / "refine.vive", ROOTS[3:], (METRIC,))))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-subpel", "mpegvideo/subpel_search/ffmpeg.patch", "libavcodec/motion_est",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video,mpeg4,h261,h263,h263p,snow",),
                  co_compiled=(("libavcodec/motion_est", LIBRARY),))
