"""Register checked four-vector and interlaced macroblock search."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from . import Package

HERE = Path(__file__).resolve().parents[2] / "mpegvideo/partition_search"
SOURCE = HERE / "parts.vive"
ROOTS = ("mpv_me_part_finish", "mpv_me_four", "mpv_me_fields")
LIBRARY = NativeLibrary(HERE,"vive_mpv_me_parts.h","mpv_me_parts_adapter.h","VIVE_MPV_ME_PARTS_LOCAL",
                        "libvive_mpv_me_parts.a",((SOURCE,ROOTS,(SOURCE,)),))


def library(out, compiler, cc, runtime, *, local_exports=False):
    return LIBRARY.build(out, runtime.parent, compiler, cc, local_exports)


package = Package("mpv-me-parts","mpegvideo/partition_search/ffmpeg.patch","libavcodec/motion_est",
                  ROOTS,library,("--enable-encoder=mpeg2video,mpeg4,h263,h263p",))
