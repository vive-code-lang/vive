"""Bind the checked packed RGB selector and slice plan to FFmpeg's row functions."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb_dispatch"
ROOTS = ("sws_rgb_select", "sws_rgb_slice")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_sws_rgb_dispatch.h", "swscale_rgb_dispatch.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(DIRECTORY.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    source = DIRECTORY / "dispatch.vive"
    return archive_exports(out, native, runtime, cc, "vive_sws_rgb_dispatch.h",
                           "libvive_sws_rgb_dispatch.a", [(source, ROOTS, (source,))])


package = Package("swscale-rgb-dispatch", "swscale/rgb_dispatch/ffmpeg.patch",
                  "libswscale/swscale_unscaled", ROOTS, library, ("--enable-filter=scale,format",))
