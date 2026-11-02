"""Build the checked DPX stream, raster and header operations."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent

def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_dpx.h", out / "vive_dpx.h")
    groups = [
        (HERE / "header.vive", ("dpx_header", "dpx_write_header"), ()),
        (HERE / "layout.vive", ("dpx_input_layout", "dpx_output_layout"), ()),
        (HERE / "encode.vive", ("dpx_pack_row",), ()),
        (HERE / "decode.vive", ("dpx_unpack_row",), ()),
        (HERE / "parser.vive", ("dpx_frame_end",), ()),
    ]
    return archive_exports(out, native, runtime, cc, "vive_dpx.h", "libvive_dpx.a", groups,
                           flags=("-O3",), value_roots=("dpx_header", "dpx_input_layout", "dpx_output_layout", "dpx_frame_end"),
                           inline_private=tuple(source for source, _, _ in groups))

