"""Build checked H.266 motion-compensation reference geometry."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from h26x.vvc_intra_pixels.build import FLAGS

HERE = Path(__file__).resolve().parent
ROOTS = ("vvc_motion_edges",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "adapter.h", out / "vvc_motion_edge_adapter.h")
    copyfile(HERE / "vive_vvc_motion_edges.h", out / "vive_vvc_motion_edges.h")
    return archive_exports(out, native, runtime, cc, "vive_vvc_motion_edges.h", "libvive_vvc_motion_edges.a",
                           [(HERE / "edges.vive", ROOTS, ())])
