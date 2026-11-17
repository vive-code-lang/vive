"""Build the checked H.266 intra-prediction kernels and FFmpeg's immutable coefficients."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from upstream.registration import checked_tables

HERE = Path(__file__).resolve().parent
GROUPS = {
    "pixels.vive": ("vvc_intra_planar", "vvc_intra_dc", "vvc_intra_line"),
    "angular.vive": ("vvc_intra_angular_support", "vvc_intra_angular"),
    "mip.vive": ("vvc_intra_mip_source", "vvc_intra_mip"),
}
MATRIX_ADDRESS = "vvc_intra_mip_address"
TABLES = {
    "mip_matrix_4x4": (16, 16, 4), "mip_matrix_8x8": (8, 16, 8), "mip_matrix_16x16": (6, 64, 7),
    "ff_vvc_intra_luma_filter": (2, 32, 4),
}
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc,mov",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def table_initializer(name, image):
    groups, rows, cols = TABLES[name]
    signed = name == "ff_vvc_intra_luma_filter"
    values = iter(v - 256 if signed and v >= 128 else v for v in image)
    result = []
    for _ in range(groups):
        result.append("    {")
        for _ in range(rows):
            result.append("        { " + ", ".join(str(next(values)) for _ in range(cols)) + " },")
        result.append("    },")
    return "\n".join(result) + "\n"


def library(out, native, cc, runtime):
    include = out / "vvc_intra_pixels"
    include.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "pixel_plane.h", out / "h26x_pixel_plane.h")
    copyfile(HERE / "vive_vvc_intra_pixels.h", out / "vive_vvc_intra_pixels.h")
    for name in ("plane.h", "template.h"):
        copyfile(HERE / name, include / name)
    for name, _, values in checked_tables(native, HERE / "tables.vive"):
        (include / (name + ".inc")).write_text(table_initializer(name, values))
    groups = GROUPS | {"mip.vive": (*GROUPS["mip.vive"], MATRIX_ADDRESS)}
    return archive_exports(out, native, runtime, cc, "vive_vvc_intra_pixels.h", "libvive_vvc_intra_pixels.a",
                           [(HERE / source, roots, ()) for source, roots in groups.items()])
