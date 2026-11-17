"""Build FFmpeg's registered Snow picture, subband and reference-frame management."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

ROOTS = {"context.vive": ("snow_reference_scales", "snow_initialize", "snow_blocks", "snow_prepare_references", "snow_shutdown"),
         "bands.vive": ("snow_seed_model", "snow_reset_models", "snow_subbands")}
FLAGS = ("--enable-encoder=snow", "--enable-decoder=snow,rawvideo", "--enable-demuxer=nut,avi,rawvideo",
         "--enable-muxer=nut,avi,framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, ROOTS,
                                "snow_context.h", "VIVE_SNOW_CONTEXT_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="snow", groups=ROOTS, version3=False)
