"""Build the registered H.266 luma, chroma and LADF deblocking DSP."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_deblock_window", "vvc_deblock", "vvc_ladf")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_deblock_pixels.h"
    copyfile(HERE / header, out / header)
    copyfile(HERE / "template.h", out / "vvc_deblock_pixels_template.h")
    return archive_exports(out, native, runtime, cc, header, "libvive_vvc_deblock_pixels.a",
                           [(HERE / "filter.vive", ROOTS, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
