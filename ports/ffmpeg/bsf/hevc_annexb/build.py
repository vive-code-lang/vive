"""Build FFmpeg n8.1.1 with the stock or checked registered hevc_mp4toannexb filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"wire.vive": ("hevc_annexb_existing", "hevc_annexb_config", "hevc_annexb_packet", "hevc_annexb_emit"),
          "filter.vive": ("hevc_annexb_install", "hevc_annexb_filter")}
FLAGS = ["--enable-demuxer=hevc,mov,matroska", "--enable-parser=hevc",
         "--enable-decoder=hevc,wrapped_avframe,pcm_s16le", "--enable-bsf=hevc_mp4toannexb,extract_extradata,setts,hevc_metadata",
         "--enable-muxer=hevc,mov,mp4,md5,framemd5,framecrc,rawvideo,nut"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "hevc_annexb_vive.h", "VIVE_HEVC_ANNEXB_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE,__doc__), HERE, FLAGS, library)
