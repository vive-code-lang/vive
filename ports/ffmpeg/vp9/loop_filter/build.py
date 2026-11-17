from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("vp9_filter_plane", "vp9_filter_pixels")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_loop_filter.h"
    copyfile(HERE.parent / "dsp_providers.h", out / "vive_vp9_dsp_providers.h")
    for name in (header, "vp9_loop_filter_host.h", "vp9_filter_dsp.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "edges.vive"
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_loop_filter.a",
                           [(source, ROOTS[:1], (source,)), (HERE / "pixels.vive", ROOTS[1:], ())])
