"""Register the direct BGR24-to-YUV420P writer in FFmpeg's libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb_yuv_callbacks"
ROOTS = ("sws_bgr24_slice",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_rgb_yuv.h"
    for name in (header, "swscale_rgb_yuv_adapter.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(DIRECTORY.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_rgb_yuv.a",
                           [(DIRECTORY / "slice.vive", ROOTS, ())])


package = Package("swscale-rgb-yuv", "swscale/rgb_yuv_callbacks/ffmpeg.patch",
                  "libswscale/rgb2rgb", ROOTS, library, ("--enable-filter=scale,format",))
