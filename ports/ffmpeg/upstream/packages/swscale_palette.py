"""Expand indexed color slices through libswscale's public converters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

HERE = Path(__file__).resolve().parents[2] / "swscale/palette"
ROOTS = ("sws_pal_packed", "sws_pal_planar", "sws_pal_shared")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_palette.h", "swscale_palette_slice.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    unit = HERE / "expand.vive"
    return archive_exports(out, compiler, runtime, cc, "vive_swscale_palette.h", "libvive_swscale_palette.a",
                           [(unit, ROOTS, (unit,))])


package = Package("swscale-palette", "swscale/palette/ffmpeg.patch", "libswscale/swscale_unscaled", ROOTS,
                  library, ("--enable-filter=scale,format",))
