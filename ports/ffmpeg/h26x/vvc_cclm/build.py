"""Build the checked H.266 cross-component linear prediction worker."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvc_cclm_requests", "vvc_cclm_predict")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_vvc_cclm.h", out / "vive_vvc_cclm.h")
    copyfile(HERE / "template.h", out / "vvc_cclm_template.h")
    copyfile(HERE.parent / "pixel_plane.h", out / "h26x_pixel_plane.h")
    return archive_exports(out, native, runtime, cc, "vive_vvc_cclm.h", "libvive_vvc_cclm.a",
                           [(HERE / "predict.vive", ROOTS, ())])
