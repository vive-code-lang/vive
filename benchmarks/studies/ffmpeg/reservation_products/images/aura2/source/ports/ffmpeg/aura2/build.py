"""Build the registered FFmpeg Aura 2 decoder."""
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

GROUPS = {"aura2.vive": ("aura2_width", "aura2_layout", "aura2_plane", "aura2_disjoint", "aura2_row")}
FLAGS = ["--enable-decoder=aura2", "--enable-demuxer=avi", "--enable-muxer=framecrc,rawvideo"]


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                GROUPS, "aura2_vive.h", "VIVE_AURA2_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    if not any(argument.partition("=")[0] == "--cc" for argument in sys.argv[1:]):
        args.cc = os.environ.get("CC") or "clang"
    annexb_build.registered(args, HERE, FLAGS, library, unit="aura", groups=GROUPS, version3=False)
