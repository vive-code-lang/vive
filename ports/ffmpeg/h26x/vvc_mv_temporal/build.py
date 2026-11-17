"""Build the H.266 temporal and subblock motion-vector derivations."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

VECTORS = ("vvc_mv_scale", "vvc_mv_round", "vvc_mv_clip")
TEMPORAL = ("vvc_mv_no_backward", "vvc_mv_temporal", "vvc_mv_subblocks")
ROOTS = VECTORS + TEMPORAL


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_mv_temporal.h"
    copyfile(HERE / header, out / header)
    for family in ("temporal", "subblock"):
        copyfile(HERE / (family + "_adapter.h"), out / (family + "_vvc_mv_adapter.h"))
    temporal = HERE / "temporal.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_vvc_mv_temporal.a",
                           [(HERE / "vector.vive", VECTORS, ()), (temporal, TEMPORAL, (temporal,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
