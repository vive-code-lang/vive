"""Build VVC spatial-prediction dispatch and reference filtering."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

PREDICT = ("vvc_intra_predict",)
FILTERS = ("vvc_intra_filter_edges", "vvc_intra_combine")


def library(out, native, cc, runtime, flags=()):
    include = out / "vvc_intra_predict"
    include.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_vvc_intra_predict.h", out / "vive_vvc_intra_predict.h")
    copyfile(HERE.parents[1] / "avutil/plane_span.h", include / "plane_span.h")
    for header in ("dispatch.h", "filter.h", "predict.h"):
        copyfile(HERE / header, include / header)
    driver = HERE / "predict.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_intra_predict.h", "libvive_vvc_intra_predict.a",
                           [(driver, PREDICT, (driver,)), (HERE / "filter.vive", FILTERS, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
