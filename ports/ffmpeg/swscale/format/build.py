"""Build the checked AVFrame format and colorspace planner."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PIXELS = ("sws_fmt_pixel_type", "sws_fmt_pixels")
COLOR = ("sws_fmt_colors", "sws_fmt_range", "sws_fmt_matrix", "sws_fmt_bayer")
FRAMES = ("sws_fmt_capability", "sws_fmt_admit", "sws_fmt_frame", "sws_fmt_infer",
          "sws_fmt_hdr", "sws_fmt_equal", "sws_fmt_visit")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_format.h", "format_pixels.h", "format_colors.h", "format_frames.h"):
        copyfile(HERE / name, out / name)
    frame = HERE / "frames.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_format.h", "libvive_swscale_format.a",
                           [(HERE / "pixels.vive", PIXELS, ()), (HERE / "colors.vive", COLOR, ()),
                            (frame, FRAMES, (frame,))])
