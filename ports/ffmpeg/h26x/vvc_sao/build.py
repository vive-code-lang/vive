"""Register the common HEVC/VVC SAO workers on the public VVC decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build
from h26x.hevc_dsp import build as hevc_dsp

ROOTS = hevc_dsp.ROOTS["../hevc_filter/sao.vive"]
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc,mov,matroska",
         "--enable-filter=scale", "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime):
    # Both codecs link the same DSP archive. Install the callback's typed
    # headers in this provider's private include directory as well.
    for header in ("sao_callbacks.h", "hevc_filter.h"):
        copyfile(HERE.parent / "hevc_filter" / header, out / header)
    copyfile(HERE / "vvc_sao_adapter.h", out / "vvc_sao_adapter.h")
    return out / "libvive_hevc_dsp.a"


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        hevc_dsp.library(out, core, native, cc, flags)
        return library(out, native, cc, core / "runtime")

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
