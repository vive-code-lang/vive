"""Build the shared FFmpeg H.274 film-grain provider for AVC, HEVC and VVC."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

GROUPS = {"grain.vive": ("h274_film_grain", "h274_plane", "h274_render", "h274_supported"),
          "pattern.vive": ("h274_pattern",)}
FLAGS = ("--enable-parser=h264,hevc,vvc", "--enable-decoder=h264,hevc,vvc",
         "--enable-demuxer=h264,hevc,vvc,mov", "--enable-muxer=framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                GROUPS, "vive_h274.h", "VIVE_H274_LOCAL",
                                extra_headers=(HERE.parents[1] / "avutil/overlap_view.h",))


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="h274", groups=GROUPS, version3=False)
