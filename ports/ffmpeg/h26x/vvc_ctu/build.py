"""Build the VVC decoder with checked coding-tree partitioning."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_ctu_partition", "vvc_ctu_dual", "vvc_ctu_channel_range")
RULES = ("vvc_ctu_splits", "vvc_ctu_mode_rule")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_ctu.h", "partition_adapter.h"):
        copyfile(HERE / name, out / name)
    module = HERE / "partition.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_ctu.h", "libvive_vvc_ctu.a",
                           [(module, ROOTS + RULES, (module,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
