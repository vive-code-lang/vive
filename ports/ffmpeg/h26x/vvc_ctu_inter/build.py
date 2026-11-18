"""Build VVC with checked inter coding-unit syntax and motion refinement."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_ctu_inter_data", "vvc_ctu_inter_copy")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    copyfile(HERE / "vive_vvc_ctu_inter.h", out / "vive_vvc_ctu_inter.h")
    copyfile(HERE / "inter_adapter.h", out / "vvc_ctu_inter_adapter.h")
    copyfile(HERE.parent / "vvc_mvs" / "field.h", out / "vvc_mv_field.h")
    driver = HERE / "driver.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_ctu_inter.h", "libvive_vvc_ctu_inter.a",
                           [(driver, ROOTS, (driver, HERE / "merge.vive", HERE / "coded.vive"))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
