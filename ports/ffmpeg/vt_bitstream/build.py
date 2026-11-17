"""Build the configuration-record and packet workers used by Apple VideoToolbox."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

GROUPS = {
    "../h26x/nal_escape.vive": ("h26x_escaped_size",),
    "records.vive": ("vt_avcc_size", "vt_avcc_write", "vt_parameter_unit",
                     "vt_hvcc_header", "vt_hvcc_group", "vt_hvcc_arrays"),
    "pixel_format.vive": ("vt_pixel_layout",),
    "esds.vive": ("vt_esds_write",),
    "packet.vive": ("vt_packet_write", "vt_avc_packet", "vt_avc_parameters"),
}
FLAGS = ("--enable-videotoolbox", "--enable-hwaccel=h264_videotoolbox,hevc_videotoolbox",
         "--enable-parser=h264,hevc", "--enable-decoder=h264,hevc", "--enable-demuxer=h264,hevc,mov,mpegts",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vive_vt_bitstream.h", "VIVE_VT_BITSTREAM_LOCAL")


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="videotoolbox", groups=GROUPS, version3=False)
