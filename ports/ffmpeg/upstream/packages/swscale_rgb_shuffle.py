"""Checked byte shuffles and packed RGB conversions in FFmpeg's libswscale."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from . import Package

DIRECTORY = Path(__file__).resolve().parents[2] / "swscale/rgb_shuffle"
ROWS = ("sws_rgb_packed", "sws_rgb_wide", "sws_rgb_shuffle")
ORDERED = ("sws_rgb_footprint", "sws_rgb_ordered")
ROOTS = (*ROWS, *ORDERED)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_swscale_rgb_shuffle.h"
    for name in (header, "swscale_rgb_shuffle_adapter.h", "swscale_rgb_alias.h",
                 "alias_x86.h", "alias_aarch64.h", "alias_riscv.h"):
        copyfile(DIRECTORY / name, out / name)
    copyfile(DIRECTORY.parents[1] / "avutil/overlap_view.h", out / "overlap_view.h")
    ordered = DIRECTORY / "alias.vive"
    archive = archive_exports(out, native, runtime, cc, header, "libvive_swscale_rgb_shuffle.a",
                              [(DIRECTORY / "rows.vive", ROWS, ()), (ordered, ORDERED, ())],
                              asm_modules={ordered: (DIRECTORY / "alias_riscv.vive",)})
    declarations = []
    for name in ORDERED:
        with (out / (name + ".c")).open() as unit:
            line = next(line for line in unit if line.startswith("bool vive_" + name + "("))
            declarations.append(line.split(" {", 1)[0] + ";\n")
    (out / "swscale_rgb_ordered_abi.h").write_text(
        "#ifndef VIVE_SWS_RGB_ORDERED_ABI_H\n#define VIVE_SWS_RGB_ORDERED_ABI_H\n" +
        "".join(declarations) + "#endif\n")
    return archive


package = Package("swscale-rgb-shuffle", "swscale/rgb_shuffle/ffmpeg.patch", "libswscale/rgb2rgb",
                  ROOTS, library, ("--enable-filter=scale,format",))
