"""Build VVC with checked coding-tree reconstruction, block copy, and palette prediction."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_reconstruct_ctu", "vvc_palette_scale")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_reconstruct.h", "vvc_reconstruction_adapter.h"):
        copyfile(HERE / name, out / name)
    driver = HERE / "driver.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_reconstruct.h", "libvive_vvc_reconstruct.a",
                           [(driver, ROOTS, (driver, HERE / "copy.vive"))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
