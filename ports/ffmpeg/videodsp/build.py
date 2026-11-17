"""Build the registered FFmpeg video edge helper for byte and word samples."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"edge.vive": ("video_edge_window", "video_edge_copy")}
FLAGS = ("--enable-decoder=hevc,h264,mpeg4,mpeg2video,vp8,vp9,vc1,rv30,rv40,cavs,snow,dirac,vvc",
         "--enable-demuxer=hevc,h264,mpegvideo,m4v,mpegts,mov,matroska,avi,ivf,vc1,rm,cavsvideo,vvc,ogg,nut,dirac",
         "--enable-parser=hevc,h264,mpegvideo,mpeg4video,vp8,vp9,vc1,cavsvideo,dirac,vvc,rv34",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "vive_video_edge.h", "VIVE_VIDEO_EDGE_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="videodsp", groups=ROOTS, version3=False)
