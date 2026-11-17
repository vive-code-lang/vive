"""Build FFmpeg with the RealVideo and Sorenson four-point inverse transforms."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

RV = ("rv34_inverse", "rv34_inverse_dc", "rv34_add", "rv34_add_dc")
SVQ = ("svq3_luma_dc", "svq3_add")
FLAGS = ("--enable-decoder=rv30,rv40,svq3", "--enable-parser=rv34",
         "--enable-demuxer=rm,mov", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                {"transform.vive": RV + SVQ}, "rv34_transform.h",
                                "VIVE_RV34_TRANSFORM_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, (*FLAGS, "--enable-zlib"), library, version3=False)
    if args.mode == "vive":
        for unit, roots in (("rv34dsp", RV), ("svq3", SVQ)):
            annexb_build.check_registered_exports(args.out/"vive", unit, {"transform.vive": roots},
                                                 args.local_exports)
