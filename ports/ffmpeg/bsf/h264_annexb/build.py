"""Build FFmpeg n8.1.1 with the stock or checked registered h264_mp4toannexb filter."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"wire.vive": ("annexb_existing", "annexb_config", "annexb_config_unit", "annexb_plan", "annexb_walk"),
          "filter.vive": ("annexb_install", "annexb_filter", "annexb_close", "annexb_reset")}
FLAGS = ["--enable-demuxer=mov,h264,matroska", "--enable-parser=h264", "--enable-decoder=h264,wrapped_avframe,pcm_s16le",
         "--enable-bsf=h264_mp4toannexb,h264_metadata,extract_extradata",
         "--enable-muxer=h264,framecrc,framemd5,rawvideo,nut,mov,md5"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "annexb_vive.h", "VIVE_ANNEXB_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE,__doc__), HERE, FLAGS, library)
