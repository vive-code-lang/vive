"""Build the Surface decoder workers called by libavcodec's WMA Lossless registration."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {
    "open": ("wmall_stream_info",),
    "packet": ("wmall_packet", "wmall_flush"),
    "history": ("wmall_filter_history",),
    "frame": ("wmall_decode_frame",),
    "tile": ("wmall_decode_tile", "wmall_tile_group", "wmall_dequantize"),
    "syntax": ("wmall_tiles", "wmall_ac_header", "wmall_mclms_header", "wmall_cdlms_header", "wmall_lpc_header", "wmall_residues", "wmall_raw_plane"),
    "predict": ("wmall_stereo", "wmall_reconstruct_ac", "wmall_update_speed", "wmall_cdlms_stage", "wmall_mclms", "wmall_pcm"),
}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("wmall*.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / (module + ".vive"), roots,
               (HERE / (module + ".vive"),) if module in ("frame", "tile", "packet", "history") else ())
              for module, roots in MODULES.items()]
    groups.append((HERE.parent / "wma/frame_size.vive", ("wma_frame_len_bits",), ()))
    return archive_exports(out, compiler, runtime, cc, "wmall.h", "libvive_wma_lossless.a",
                           groups)
