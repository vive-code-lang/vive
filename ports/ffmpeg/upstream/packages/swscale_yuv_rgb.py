"""Register the checked planar YUV color writers in libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/yuv_rgb_callbacks"
GROUPS = ((DIRECTORY.parent / "direct_rgb.vive", ("sws_direct_rgb",), ()),
          (DIRECTORY / "layout.vive", ("sws_yuv_slice_layout",), ()),
          (DIRECTORY / "lookup.vive", ("sws_yuv_lookup", "sws_prepare_yuv_lookup"), ()),
          (DIRECTORY / "packed_order.vive", ("sws_yuv_packed_order",), (DIRECTORY / "ordered_io.vive",)),
          (DIRECTORY / "alpha.vive", ("sws_yuv_alpha", "sws_yuv_mixed"), ()),
          (DIRECTORY / "dither_order.vive", ("sws_yuv_dither_order", "sws_yuv_mono_order"), (DIRECTORY / "ordered_io.vive",)),
          (DIRECTORY / "dither.vive", ("sws_yuv_dither", "sws_yuv_mono", "sws_yuv_dither16"), ()),
          (DIRECTORY / "ordered_gbr.vive", ("sws_gbr_order",), (DIRECTORY / "ordered_io.vive",)),
          (DIRECTORY / "gbr.vive", ("sws_gbr_lookup", "sws_gbr_direct"), ()),
          (DIRECTORY / "nv_rgb.vive", ("sws_nv_rgb",), ()),
          (DIRECTORY / "tables.vive", ("sws_yuv_coefficient_index", "sws_yuv_table_coefficients",
                                       "sws_yuv_table_layout", "sws_yuv_table_values", "sws_yuv_table_offsets"), ()))
ROOTS = tuple(root for _, names, _ in GROUPS for root in names)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_yuv_rgb.h"
    for file in DIRECTORY.glob("*.h"):
        copyfile(file, out / file.name)
    copyfile(DIRECTORY.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(DIRECTORY.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    return archive_exports(out, native, runtime, cc, header, "libvive_swscale_yuv_rgb.a", GROUPS)


package = Package("swscale-yuv-rgb", "swscale/yuv_rgb_callbacks/ffmpeg.patch",
                  "libswscale/yuv2rgb", ROOTS, library, ("--enable-filter=scale,format",))
