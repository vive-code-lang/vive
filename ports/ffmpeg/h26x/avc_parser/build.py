"""Build the registered H.264 access-unit parser."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"framing.vive": ("avc_frame_end",), "mmco.vive": ("avc_mmco_reset",),
          "slice.vive": ("avc_parse_slice",), "packet.vive": ("avc_packet_nals", "avc_packet_parse", "avc_packet_init", "avc_packet_close")}
HEADERS = ("avc_mmco_api.h", "avc_mmco_adapter.h", "avc_slice_api.h", "avc_slice_adapter.h",
           "avc_packet.h", "avc_packet_adapter.h", "../bit_context.h")
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vive_avc_parser.h", "VIVE_AVC_PARSER_LOCAL",
                                extra_headers=tuple(HERE / name for name in HEADERS))


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_parser", groups=GROUPS,
                            version3=False)
