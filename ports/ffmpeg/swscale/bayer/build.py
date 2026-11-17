"""Build the shared four-mosaic Bayer demosaicer for public libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_bayer_run", "sws_bayer_tile")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_swscale_bayer.h", "swscale_bayer.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    source = HERE / "demosaic.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_bayer.h",
                           "libvive_swscale_bayer.a", [(source, ROOTS, (source,))])
