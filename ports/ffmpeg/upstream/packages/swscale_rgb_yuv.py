"""Register the direct BGR24-to-YUV420P writer in FFmpeg's libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb_yuv_callbacks"
ROOTS = ("sws_bgr24_slice", "swbgr_stage", "sws_bgr_dispatch")
MMX = ("swbgr_mmx_shape", "sws_bgr_mmx")
MMX_CONFIG = ("ARCH_X86_32", "HAVE_INLINE_ASM", "HAVE_EBX_AVAILABLE", "HAVE_EBP_AVAILABLE")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_rgb_yuv.h"
    for name in (header, "swscale_rgb_yuv_adapter.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(DIRECTORY.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(DIRECTORY / "mmx_binding.h", out / "swscale_bgr_mmx_binding.h")
    for name in ("shared_rows.h", "overlap_view.h"):
        copyfile(DIRECTORY.parents[1] / "avutil" / name, out / name)
    dispatch = DIRECTORY / "dispatch.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_rgb_yuv.a",
                           [(dispatch, (ROOTS[2],), (dispatch,)), (DIRECTORY / "slice.vive", (ROOTS[0],), ()),
                            (DIRECTORY / "ordered.vive", (ROOTS[1], MMX[0]), (DIRECTORY / "memory.vive",)),
                            (DIRECTORY / "mmx.vive", (MMX[1],), (DIRECTORY / "memory.vive",))])


package = Package("swscale-rgb-yuv", "swscale/rgb_yuv_callbacks/ffmpeg.patch",
                  "libswscale/rgb2rgb", ROOTS, library, ("--enable-filter=scale,format",),
                  configured_roots=tuple((MMX_CONFIG, name) for name in MMX))
