"""Register bidirectional vector refinement in MPEG B-picture encoders."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/bidir_search"
SOURCE = HERE / "refine.vive"
ROOTS = ("mpv_me_bidir_candidates", "mpv_me_bidir")
LIBRARY = NativeLibrary(HERE, "vive_mpv_bidir.h", "mpv_bidir_adapter.h",
                        "VIVE_MPV_BIDIR_LOCAL", "libvive_mpv_bidir.a", ((SOURCE, ROOTS, (SOURCE,)),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-bidir", "mpegvideo/bidir_search/ffmpeg.patch", "libavcodec/motion_est",
                  ROOTS, library, ("--enable-encoder=mpeg1video,mpeg2video,mpeg4",),
                  co_compiled=(("libavcodec/motion_est", LIBRARY),))
