"""Build the checked JPEG-LS RGB sample-interleaved decoder in FFmpeg."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from mjpeg.jpegls_state.build import FLAGS

GROUPS = {"sample.vive": ("jls_sample_layout", "jls_sample_line")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports, GROUPS,
                                "jpegls_sample_vive.h", "VIVE_JPEGLS_SAMPLE_LOCAL")


if __name__ == "__main__":
    annexb_build.registered(annexb_build.options(HERE, __doc__), HERE, FLAGS, library,
                            unit="jpeglsdec", groups=GROUPS)
