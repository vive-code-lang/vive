"""Register FFmpeg's aligned and unaligned 8×8 sample and residual readers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"blocks.vive": ("pixblock_wide", "pixblock_get", "pixblock_diff")}
FLAGS = ("--enable-encoder=mpeg2video,dnxhd", "--enable-decoder=mpeg2video,dnxhd,rawvideo",
         "--enable-parser=mpegvideo,dnxhd", "--enable-demuxer=rawvideo,mpegvideo,dnxhd",
         "--enable-muxer=mpeg2video,dnxhd,framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "avutil/plane_span.h", out / "ffmpeg_plane_span.h")
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "pixblock_vive.h", "VIVE_PIXBLOCK_LOCAL")


if __name__ == "__main__":
    options = annexb_build.options(HERE, __doc__)
    annexb_build.registered(options, HERE, FLAGS, library, unit="pixblockdsp", groups=ROOTS, version3=False)
