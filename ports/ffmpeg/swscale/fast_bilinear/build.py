"""Build the portable fast-bilinear luma and chroma callbacks."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("sws_fast_bilinear", "sws_fast_segments", "sws_fast_vsx")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_swscale_fast.h", "swscale_fast.h", "swscale_fast_vsx.h"):
        copyfile(HERE / header, out / header)
    copyfile(HERE.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    return archive_exports(out, native, runtime, cc, "vive_swscale_fast.h",
                           "libvive_swscale_fast.a", [(HERE / "fast.vive", ROOTS, ())])
