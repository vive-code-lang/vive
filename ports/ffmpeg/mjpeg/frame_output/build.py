"""Build checked JPEG pixel processing and AVFrame presentation."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PIXELS = ("mjpeg_output_horizontal", "mjpeg_output_vertical", "mjpeg_output_color_row")
ROOTS = (*PIXELS, "mjpeg_output_frame")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("mjpeg_output.h", "mjpeg_output_adapter.h"):
        shutil.copyfile(HERE / header, link / header)
    render = HERE / "render.vive"
    return archive_exports(link, compiler, runtime, cc, "mjpeg_output.h", "libvive_mjpeg_output.a",
                           ((HERE / "pixels.vive", PIXELS, ()), (render, ROOTS[-1:], (render,))))
