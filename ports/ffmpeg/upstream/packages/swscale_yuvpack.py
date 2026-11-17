"""Register the selected direct planar YUV to packed 4:2:2 writers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb2rgb/pack"
ROOTS = ("sws_422_pairs", "sws_pack_422")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_yuvpack.h"
    for name in (header, "swscale_yuvpack_adapter.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY.parents[2] / "avutil/overlap_view.h", out / "overlap_view.h")
    copyfile(DIRECTORY.parents[2] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(DIRECTORY.parents[1] / "avframe_span.h", out / "swscale_avframe_span.h")
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_yuvpack.a",
                           [(DIRECTORY / "pack.vive", ROOTS, ())])


package = Package("swscale-yuvpack", "swscale/rgb2rgb/pack/ffmpeg.patch",
                  "libswscale/rgb2rgb", ROOTS, library, ("--enable-filter=scale,format",))
