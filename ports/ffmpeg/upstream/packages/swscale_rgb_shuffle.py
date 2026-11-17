"""Checked byte shuffles and packed RGB conversions in FFmpeg's libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb_shuffle"
ROOTS = ("sws_rgb_packed", "sws_rgb_wide", "sws_rgb_shuffle")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_rgb_shuffle.h"
    for name in (header, "swscale_rgb_shuffle_adapter.h"):
        copyfile(DIRECTORY / name, out / name)
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_rgb_shuffle.a",
                           [(DIRECTORY / "rows.vive", ROOTS, ())])


package = Package("swscale-rgb-shuffle", "swscale/rgb_shuffle/ffmpeg.patch", "libswscale/rgb2rgb",
                  ROOTS, library, ("--enable-filter=scale,format",))
