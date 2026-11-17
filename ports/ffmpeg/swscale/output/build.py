"""Build Surface sample storage and pixel writers for libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from .arm import metadata as arm
from .high_rgb import metadata as high_rgb
from .packed_rgb import metadata as packed_rgb
from .packed_yuv import metadata as packed_yuv
from .power import metadata as power
from .x86 import metadata as x86

HERE = Path(__file__).resolve().parent
PLANES = ("sws_out_plane_single", "sws_out_plane_rows", "sws_out_add_tap")
FAMILIES = (arm, high_rgb, packed_rgb, packed_yuv, power, x86)
ROOTS = PLANES + tuple(root for family in FAMILIES for _, names, _ in family.GROUPS for root in names)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_swscale_output.h", "swscale_output_planes.h", "swscale_output_dispatch.h",
                 "swscale_output_rows.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "planes.vive"
    groups = [(source, PLANES, (source, runtime.parent / "std/ambient_f32.vive"))]
    flags = []
    for family in FAMILIES:
        groups.extend(family.GROUPS)
        for header in family.HEADERS:
            copyfile(header, out / header.name)
        flags.extend(("-include", out / family.PUBLIC_HEADER))
    return archive_exports(out, native, runtime, cc, "vive_swscale_output.h", "libvive_swscale_output.a",
                           groups, flags)
