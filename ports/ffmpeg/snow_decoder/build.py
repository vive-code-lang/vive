"""Build FFmpeg's registered Snow video decoder with checked Surface workers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {
    "entropy.vive": ("snow_start_coder", "snow_read_code"),
    "header.vive": ("snow_decode_header",),
    "coefficients.vive": ("snow_unpack_coefficients", "snow_expand_row", "snow_dequantize_row",
                          "snow_correlate_row", "snow_project_band"),
    "blocks.vive": ("snow_decode_blocks",),
    "frame.vive": ("snow_copy_samples", "snow_scale_residual", "snow_decode_frame", "snow_decoder_close"),
}
FLAGS = ("--enable-encoder=snow", "--enable-decoder=snow,rawvideo",
         "--enable-demuxer=rawvideo,nut,avi", "--enable-muxer=nut,avi,framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    headers = [HERE / name for name in ("entropy_adapter.h", "header_adapter.h", "coefficients_adapter.h",
                                        "blocks_adapter.h", "frame_adapter.h")]
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "snow_decoder.h", "VIVE_SNOW_DECODER_LOCAL", extra_headers=headers)


if __name__ == "__main__":
    from upstream.packages.snow_motion import package as motion
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="snowdec", groups=ROOTS, version3=False, companions=(motion,))
