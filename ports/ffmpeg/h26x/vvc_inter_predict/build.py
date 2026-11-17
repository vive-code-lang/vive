"""Build VVC inter prediction and subblock traversal."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

REGULAR = ("vvc_inter_refs", "vvc_inter_regular")
BLOCKS = ("vvc_inter_blocks", "vvc_inter_ctu")


def library(out, native, cc, runtime, flags=()):
    include = out / "vvc_inter_predict"
    include.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_vvc_inter_predict.h", out / "vive_vvc_inter_predict.h")
    copyfile(HERE.parents[1] / "avutil/plane_span.h", include / "plane_span.h")
    for header in ("context.h", "regular.h", "blocks.h"):
        copyfile(HERE / header, include / header)
    regular, blocks = HERE / "regular.vive", HERE / "blocks.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_inter_predict.h", "libvive_vvc_inter_predict.a",
                           [(regular, (*REGULAR, "vvc_ciip_sides"), (regular,)), (blocks, BLOCKS, (regular, blocks))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
