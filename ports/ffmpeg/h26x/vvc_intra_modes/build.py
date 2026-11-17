"""Build the VVC decoder with checked intra-mode and reference-edge derivation."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

MODES = tuple("vvc_intra_" + name for name in
              ("mip_size", "reference_filter", "angle", "inv_angle", "nscale", "pdpc", "wide"))
EDGE = ("vvc_intra_available",)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_intra_modes.h", "vvc_intra_mode_adapter.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, native, runtime, cc, "vive_vvc_intra_modes.h", "libvive_vvc_intra_modes.a",
                           [(HERE / "modes.vive", MODES, ()), (HERE / "edges.vive", EDGE, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
