"""Register the packed YUYV/UYVY readers in libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb2rgb/unpack"
DIRECT = ("sws_unpack_layout", "sws_unpack_yuv")
ORDERED = ("swu_ordered", "sws_unpack_rvv_strip")
ROOTS = (*DIRECT, ORDERED[0])


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_yuv_unpack.h"
    for name in (header, "swscale_yuv_unpack_adapter.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY.parents[2] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(DIRECTORY.parents[1] / "avframe_span.h", out / "swscale_avframe_span.h")
    for name in ("shared_rows.h", "overlap_view.h"):
        copyfile(DIRECTORY.parents[2] / "avutil" / name, out / name)
    ordered = DIRECTORY / "ordered.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_yuv_unpack.a",
                           [(DIRECTORY / "reader.vive", DIRECT, ()), (ordered, ORDERED, (ordered,))],
                           asm_modules={ordered: (ordered,)})


package = Package("swscale-yuv-unpack", "swscale/rgb2rgb/unpack/ffmpeg.patch",
                  "libswscale/rgb2rgb", ROOTS, library, ("--enable-filter=scale,format",),
                  configured_roots=((("ARCH_RISCV", "HAVE_RVV"), ORDERED[1]),))
