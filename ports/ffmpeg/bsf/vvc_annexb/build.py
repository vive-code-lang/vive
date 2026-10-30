"""Build FFmpeg n8.1.1 with the stock or checked registered vvc_mp4toannexb filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"wire.vive": ("vvc_annexb_existing", "vvc_annexb_config", "vvc_annexb_packet", "vvc_annexb_emit"),
          "filter.vive": ("vvc_annexb_install", "vvc_annexb_filter")}
FLAGS = ["--enable-demuxer=vvc,mov,matroska", "--enable-parser=vvc",
         "--enable-decoder=vvc,wrapped_avframe,pcm_s16le", "--enable-bsf=vvc_mp4toannexb,extract_extradata,setts,vvc_metadata",
         "--enable-muxer=vvc,mov,mp4,md5,framemd5,framecrc,rawvideo,nut"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "vvc_annexb_vive.h", "VIVE_VVC_ANNEXB_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE,__doc__), HERE, FLAGS, library)
