"""Build the checked libavutil image utilities with their public descriptor adapter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from . import layout_build, color_build

HERE = Path(__file__).resolve().parent
TRANSFER = ("img_stream_width", "img_extent", "img_rows", "img_pack_palette")
PLANES = ("img_copy_image", "img_pack_image", "img_pack_live")
ROOTS = (*layout_build.ROOTS, *color_build.ROOTS, *TRANSFER, *PLANES)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("vive_imgutils.h", "imgutils_transfer_api.h", "imgutils_layout_api.h", "imgutils_color_api.h"):
        shutil.copyfile(HERE / header, link / header)
    shutil.copyfile(HERE.parent / "overlap_view.h", link / "overlap_view.h")
    planes = HERE / "planes.vive"
    groups = (*layout_build.GROUPS, *color_build.GROUPS, (HERE / "transfer.vive", TRANSFER, ()),
              (planes, PLANES, (planes,)))
    return archive_exports(link, compiler, runtime, cc, "vive_imgutils.h", "libvive_imgutils.a", groups)
