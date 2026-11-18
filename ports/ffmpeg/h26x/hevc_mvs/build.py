"""Build the registered HEVC motion-vector predictors."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

ROOTS = ("hevc_motion_neighbours", "hevc_merge", "hevc_predict_vector")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_mvs.h"
    for name in (header, "hevc_mvs_adapter.h", "temporal_ffmpeg.h", "temporal_api.h"):
        copyfile(HERE / name, out / name)
    common = HERE / "context.vive"
    grants = (common, HERE / "temporal.vive")
    groups = [(common, ROOTS[:1], ()), (HERE / "merge.vive", ROOTS[1:2], grants),
              (HERE / "predict.vive", ROOTS[2:], grants)]
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_mvs.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
