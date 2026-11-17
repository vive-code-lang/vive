"""Compile the high-depth and subsampled pixel layout workers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROW_ROOTS = ("sws_repack_rows", "sws_pack_rgb10", "sws_half_chroma", "sws_swap_rows", "sws_swap_shared")
ORDERED = HERE / "ordered.vive"
CHROMA = HERE / "chroma_alias.vive"
ROOTS = (*ROW_ROOTS, "sws_ordered_layout", "sws_chroma_alias")


def library(out, native, cc, runtime):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_sws_layout.h", "swscale_layout.h", "swscale_layout_order.h", "swscale_half_chroma.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "avframe_span.h", out / "swscale_avframe_span.h")
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "swscale_plane_span.h")
    copyfile(HERE.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    return archive_exports(out, native, runtime, cc, "vive_sws_layout.h", "libvive_sws_layout.a",
                           [(HERE / "depth.vive", ROW_ROOTS, ()), (ORDERED, ("sws_ordered_layout",), (ORDERED,)),
                            (CHROMA, ("sws_chroma_alias",), (CHROMA,))])
