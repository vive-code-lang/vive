"""Build H.266 intra reference sample preparation from checked Surface."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from h26x.vvc_intra_pixels.build import FLAGS

HERE = Path(__file__).resolve().parent
ROOTS = ("vvc_edge_shape", "vvc_edge_collect", "vvc_edge_angular")


def library(out, native, cc, runtime):
    include = out / "vvc_intra_edges"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "template.h", include / "template.h")
    copyfile(HERE / "vive_vvc_intra_edges.h", out / "vive_vvc_intra_edges.h")
    copyfile(HERE.parent / "pixel_plane.h", out / "h26x_pixel_plane.h")
    return archive_exports(out, native, runtime, cc, "vive_vvc_intra_edges.h", "libvive_vvc_intra_edges.a",
                           [(HERE / "edges.vive", ROOTS, ())])
