"""Build the checked VVC spatial, history, and intra-block-copy motion predictors."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

GROUPS = {
    "field.vive": ("vvc_mv_same",),
    "spatial.vive": ("vvc_mv_neighbours", "vvc_mv_check_neighbour", "vvc_mv_index"),
    "ibc.vive": ("vvc_ibc_predict", "vvc_ibc_crosses_ctb"),
    "history.vive": ("vvc_hmvp_update",),
}
ROOTS = tuple(root for names in GROUPS.values() for root in names)


def library(out, native, cc, runtime, flags=()):
    includes = out / "vvc_mvs"
    includes.mkdir(exist_ok=True, parents=True)
    for name in ("native_field.h", "neighbours.h", "ibc.h", "history.h"):
        copyfile(HERE / name, includes / name)
    copyfile(HERE / "field.h", out / "vvc_mv_field.h")
    copyfile(HERE / "vive_vvc_mvs.h", out / "vive_vvc_mvs.h")
    return archive_exports(out, native, runtime, cc, "vive_vvc_mvs.h", "libvive_vvc_mvs.a",
                           [(HERE / module, names, ()) for module, names in GROUPS.items()], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
