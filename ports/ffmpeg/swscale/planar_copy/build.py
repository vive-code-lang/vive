"""Build ordinary same-size planar depth and range conversions."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_quantize_plane", "sws_fill_plane", "sws_copy_active")


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_sws_planar_copy.h", "swscale_planar_copy.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    return archive_exports(out, native, runtime, cc, "vive_sws_planar_copy.h", "libvive_sws_planar_copy.a",
                           [(HERE / "convert.vive", ROOTS, ())])
