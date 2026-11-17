"""Build the checked AVC/HEVC arithmetic decoder and HEVC syntax procedures."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

ROOTS = {
    "arithmetic.vive": ("h26x_start", "h26x_decision", "h26x_bypass_field", "h26x_bypass_sign",
                        "h26x_bypass_unary", "h26x_terminate", "h26x_vvc_decision", "h26x_skip"),
    "entry.vive": ("hevc_context_copy", "hevc_context_save", "hevc_slice_entry"),
    "initial.vive": ("hevc_probability_init",),
    "syntax.vive": ("hevc_unary_syntax", "hevc_optional_syntax", "hevc_partition_syntax",
                    "hevc_qp_delta_syntax", "hevc_mvd_syntax", "hevc_grid_syntax", "hevc_inter_direction",
                    "hevc_transform_flag", "hevc_rescale_syntax"),
}
FLAGS = ("--enable-decoder=hevc,h264,vvc", "--enable-parser=hevc,h264,vvc",
         "--enable-demuxer=hevc,h264,vvc,mov,matroska,mpegts", "--enable-muxer=framecrc,framemd5")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "hevc_cabac.h", "VIVE_HEVC_CABAC_LOCAL",
                                extra_headers=(HERE / "hevc_cabac_entry_adapter.h", HERE / "h26x_cabac_binary.h",
                                               HERE.parent / "cabac_cursor.h",
                                               HERE.parent / "avc_cabac/avc_cabac_input.h"))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
