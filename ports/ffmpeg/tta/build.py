"""Checked True Audio codec and raw format workers for libavcodec and libavformat."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent / "avformat/packet/read.vive"
SOURCES = {
    "decoder/open": ("tta_decoder_open",),
    "decoder/predict": ("tta_decode_plane",),
    "decoder/frames": ("tta_close_buffers", "tta_receive"),
    "encoder/open": ("tta_encoder_start",),
    "encoder/samples": ("tta_pack",),
    "encoder/frames": ("tta_encoder_close", "tta_send"),
    "format/header": ("tta_format_probe",),
    "format/read": ("tta_read_stream", "tta_read_packet", "tta_read_seek"),
    "mux/write": ("tta_mux_init", "tta_mux_header", "tta_mux_packet", "tta_mux_trailer", "tta_mux_close"),
}
CALLERS = {
    caller: tuple(root for module, roots in SOURCES.items() if module.startswith(group + "/") for root in roots)
    for caller, group in (("libavcodec/tta", "decoder"), ("libavcodec/ttaenc", "encoder"),
                          ("libavformat/tta", "format"), ("libavformat/ttaenc", "mux"))
}


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*/*.h"):
        copyfile(header, out / header.name)
    copyfile(HERE / "tta_exports.h", out / "tta_exports.h")
    modules = []
    for module, roots in SOURCES.items():
        source = (HERE / module).with_suffix(".vive")
        grants = ()
        if module.endswith("/open"):
            grants = (source, source.with_name("frames.vive"))
        elif module == "format/read":
            grants = (source, PACKET)
        elif module in ("decoder/frames", "encoder/frames", "mux/write"):
            grants = (source,)
        modules.append((source, roots, grants))
    return archive_exports(out, compiler, runtime, cc, "tta_exports.h", "libvive_tta.a", modules)
