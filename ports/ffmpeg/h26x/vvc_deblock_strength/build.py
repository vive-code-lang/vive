"""Build VVC with checked loop-filter boundary strength and extent maps."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_bs_ctu", "vvc_bs_edges")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_vvc_deblock_strength.h", out / "vive_vvc_deblock_strength.h")
    copyfile(HERE / "strength_adapter.h", out / "vvc_deblock_strength_adapter.h")
    copyfile(HERE.parent / "vvc_mvs" / "field.h", out / "vvc_mv_field.h")
    ctu, edges, strength = (HERE / name for name in ("ctu.vive", "edges.vive", "strength.vive"))
    return archive_exports(out, native, runtime, cc, "vive_vvc_deblock_strength.h", "libvive_vvc_deblock_strength.a",
                           [(ctu, ROOTS[:1], (ctu,)), (edges, ROOTS[1:], (edges, strength)),
                            (strength, ("vvc_bs_lengths",), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
