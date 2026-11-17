"""Build FFmpeg’s registered Snow video encoder with Surface workers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build
from snow_context.build import FLAGS

ROOTS = {
    "entropy.vive": ("snow_write_code",),
    "header.vive": ("snow_encode_header", "snow_remember_header"),
    "picture.vive": ("snow_load_row", "snow_forward_samples", "snow_restore_samples", "snow_square_error"),
    "frame.vive": ("snow_encode_picture",),
    "coefficients.vive": ("snow_encode_subband", "snow_visual_weights"),
    "quantization.vive": ("snow_quantize_band", "snow_dequantize_band", "snow_correlate_band"),
    "blocks.vive": ("snow_encode_tree", "snow_encode_blocks"),
    "search_setup.vive": ("snow_search_penalty", "snow_search_samples", "snow_search_motion", "snow_search_intra"),
    "search_tree.vive": ("snow_search_tree",),
    "refinement.vive": ("snow_refine_dc_line", "snow_refine_dc", "snow_refine_edges", "snow_refine_blend_line",
                        "snow_refine_score", "snow_refine_trial", "snow_refine_tile", "snow_refine_motion"),
    "lifecycle.vive": ("snow_enc_buffer", "snow_enc_init", "snow_enc_close"),
    "ratecontrol.vive": ("snow_enc_qlog", "snow_enc_copy_band", "snow_enc_band_sum", "snow_enc_ratecontrol"),
}


LIBRARY = NativeLibrary(
    HERE, "snow_encoder.h", "snow_encoder_adapter.h", "VIVE_SNOW_ENCODER_LOCAL", "libvive_snow_encoder.a",
    tuple((HERE / source, names,
           (HERE / source, HERE / "blocks.vive") if source == "search_tree.vive" else (HERE / source,))
          for source, names in ROOTS.items()),
    host_headers=tuple(path.name for path in sorted(HERE.glob("*.h"))
                       if path.name not in ("snow_encoder.h", "snow_encoder_adapter.h")),
)


def library(out, core, native, cc, cflags=(), local_exports=False):
    return LIBRARY.build(out, core, native, cc, local_exports, flags=("-O3", *cflags))


if __name__ == "__main__":
    from upstream.packages.range_coder import package as range_coder
    from upstream.packages.snow_motion import package as motion
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="snowenc", groups=ROOTS,
                            version3=False, companions=(range_coder, motion))
