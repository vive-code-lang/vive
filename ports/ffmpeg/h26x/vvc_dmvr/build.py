"""Build VVC decoder-side motion-vector refinement and optical-flow selection."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_dmvr_search", "vvc_dmvr_store")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_dmvr.h", "vvc_dmvr_adapter.h"):
        copyfile(HERE / name, out / name)
    driver = HERE / "search.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_dmvr.h", "libvive_vvc_dmvr.a",
                           [(driver, (*ROOTS, "vvc_dmvr_parabola"), (driver,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
