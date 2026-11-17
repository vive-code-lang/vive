"""Build checked workers used by FFmpeg's public scaling library."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PLANES = ("sws_copy_plane", "sws_copy_lane", "sws_unpack_palette", "sws_rgb_overlap")
HORIZONTAL = ("sws_horizontal",)
VERTICAL = ("sws_vertical", "sws_vertical_single", "sws_add_tap")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale.h", "swscale_planes.h", "swscale_horizontal.h", "swscale_horizontal_dispatch.h", "swscale_vertical.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    vertical = HERE / "vertical.vive"
    overlap = HERE / "rgb_overlap.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale.h", "libvive_swscale.a",
                           [(HERE / "planes.vive", PLANES[:-1], ()), (overlap, PLANES[-1:], (overlap,)), (HERE / "horizontal.vive", HORIZONTAL, ()),
                            (vertical, VERTICAL, (vertical,))])
