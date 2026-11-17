"""Build the predictive lossless readers registered in libavcodec/mjpegdec.c."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
RGB = ("jpeg_lossless_rgb_layout", "jpeg_lossless_rgb_scan")
PACKED = ("jpeg_lossless_packed_row",)
PLANAR = ("jpeg_lossless_planar_scan", "jpeg_lossless_planar_component")
ROOTS = RGB + PACKED + PLANAR


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("ljpeg_scan.h", "ljpeg_rgb_adapter.h", "planar/planar_vive.h", "planar/planar_adapter.h"):
        shutil.copyfile(HERE / name, link / Path(name).name)
    rgb = HERE / "rgb.vive"
    planar = HERE / "planar/scan.vive"
    groups = ((rgb, RGB, (rgb,)), (HERE / "packed.vive", PACKED, ()),
              (planar, PLANAR, (planar,)))
    return archive_exports(link, compiler, runtime, cc, "ljpeg_scan.h",
                           "libvive_mjpeg_lossless.a", groups)
