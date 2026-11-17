"""Export the checked Monkey's Audio decoder, frame lifecycle and sample reconstruction."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = {
    "frames": ("ape_decoder_open", "ape_decoder_close", "ape_decoder_flush", "ape_decoder_receive"),
    "packet": ("ape_packet_extent", "ape_packet_header"),
    "layers": ("ape_entropy_group", "ape_reset_filter"),
    "filter": ("ape_nn_filter",),
    "predictor_state": ("ape_predict_init",),
    "predictor_legacy": ("ape_predict_legacy",),
    "predictor_3930": ("ape_predict_3930",),
    "predictor_3950": ("ape_predict_3950_mono", "ape_predict_3950_stereo"),
    "samples": ("ape_output_plane", "ape_decorrelate", "ape_pcm_crc", "ape_pseudo_copy"),
}
CALLS = tuple(name for roots in ROOTS.values() for name in roots if name != "ape_packet_extent")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "ape_decode_exports.h"
    for name in (header, "ape_owner_registered.h"):
        shutil.copyfile(HERE / name, out / name)
    groups = []
    for module, roots in ROOTS.items():
        source = HERE / (module + ".vive")
        grants = {"frames": (source,), "layers": (HERE / "diagnostics.vive",)}.get(module, ())
        groups.append((source, roots, grants))
    return archive_exports(out, native, runtime, cc, header, "libvive_ape_decode.a", groups)
