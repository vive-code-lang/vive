from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

ROOTS = ("vp9_frame_parameters", "vp9_frame_prefix", "vp9_tile_geometry", "vp9_reference_scales",
         "vp9_reset_contexts", "vp9_partition_bounds", "vp9_prepare_tiles")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vp9_frame.h"
    copyfile(HERE.parents[1] / "bitstream/state.h", out / "vive_ff_bitstream_state.h")
    for name in (header, "vp9_frame_host.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_frame.a",
                           [(HERE / "parameters.vive", ROOTS[:1], ()), (HERE / "prefix.vive", ROOTS[1:2], ()),
                            (HERE / "layout.vive", ROOTS[2:], ())])
