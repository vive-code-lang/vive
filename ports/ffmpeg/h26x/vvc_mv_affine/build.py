"""Build the VVC affine motion-vector predictors and subblock merge driver."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

PREDICTION = ("vvc_affine_corner", "vvc_affine_from_neighbour", "vvc_affine_subblock", "vvc_affine_mvp")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_vvc_mv_affine.h"
    for name in (header, "vvc_affine_adapter.h"):
        copyfile(HERE / name, out / name)
    driver = HERE / "prediction.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_vvc_mv_affine.a",
                           [(driver, PREDICTION, (driver,)),
                            (HERE / "geometry.vive", ("vvc_affine_construct",), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
