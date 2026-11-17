"""Build the FFmpeg VVC adaptive-loop-filter controller and its halo cache."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

CTU = HERE / "ctu.vive"
ROOTS = {"ctu.vive": ("vvc_alf_save_ctu", "vvc_alf_filter_ctu"),
         "borders.vive": ("vvc_alf_save_strip", "vvc_alf_pad", "vvc_alf_chroma_limits")}
GROUPS = ((CTU, ROOTS["ctu.vive"], (CTU,)), (HERE / "borders.vive", ROOTS["borders.vive"], ()))
NATIVE = NativeLibrary(HERE, "vive_vvc_alf_control.h", "vvc_alf_control_adapter.h",
                       "VIVE_VVC_ALF_CONTROL_LOCAL", "libvive_vvc_alf_control.a", GROUPS)


def library(out, core, native, cc, cflags=(), local_exports=False):
    namespace = out / "vvc_alf_control"
    namespace.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "pixel_plane.h", namespace / "pixel_plane.h")
    return NATIVE.build(out, core, native, cc, local_exports, flags=cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vvc/filter", groups=ROOTS, version3=False)
