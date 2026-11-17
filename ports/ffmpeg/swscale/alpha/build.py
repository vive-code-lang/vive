"""Build the checked libswscale alpha compositor."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_alpha_blend", "sws_alpha_row")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_swscale_alpha.h", "swscale_alpha.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    source = HERE / "blend.vive"
    return archive_exports(out, native, runtime, cc, "vive_swscale_alpha.h",
                           "libvive_swscale_alpha.a", [(source, ROOTS, (source,))])
