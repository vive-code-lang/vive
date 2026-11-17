"""Build VVC reference-picture resampling for signed or pixel output planes."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvc_scaled_predict",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vvc_scaled_filters.h", "vvc_scaled_adapter.h"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parents[1] / "swscale/plane_span.h", link / "vive_scaled_plane_span.h")
    return archive_exports(link, compiler, runtime, cc, "vive_vvc_scaled_filters.h", "libvive_vvc_scaled_filters.a",
                           ((HERE / "prediction.vive", ROOTS, ()),))
