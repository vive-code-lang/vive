"""Build JPEG-LS regular Golomb mapping in the original encoder and decoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from mjpeg.jpegls_state.build import FLAGS

GROUPS = {"golomb.vive": ("jls_golomb_k", "jls_regular_decode", "jls_regular_encode")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "jpegls_golomb_vive.h", "VIVE_JPEGLS_GOLOMB_LOCAL")


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library)
    if args.mode == "vive":
        for unit, name in (("jpeglsdec", "jls_regular_decode"), ("jpeglsenc", "jls_regular_encode")):
            required = {"golomb.vive": ("jls_golomb_k", name)}
            annexb_build.check_registered_exports(args.out.resolve()/"vive", unit, required, args.local_exports)

