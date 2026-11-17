"""Register VVC SAO CTU selection, boundary restoration and edge-cache updates."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_sao.build import FLAGS

CONTROL = ("vvc_sao_filter_ctu", "vvc_sao_save_edges", "vvc_sao_virtual_boundary")
PIXELS = ("vvc_sao_blit", "vvc_sao_cache", "vvc_sao_extend", "vvc_sao_restore_vb")
ROOTS = (*CONTROL, *PIXELS)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vvc_sao_control.h", "vvc_sao_control_adapter.h", "vvc_sao_boundary.h",
                   "vvc_sao_pixels.h", "vvc_sao_pixels_adapter.h"):
        copyfile(HERE / header, out / header)
    controller = HERE / "ctu.vive"
    return archive_exports(out, native, runtime, cc, "vvc_sao_control.h", "libvive_vvc_sao_control.a",
                           [(HERE / "pixels.vive", PIXELS, ()), (controller, CONTROL, (controller,))],
                           flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
