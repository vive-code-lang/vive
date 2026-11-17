"""Build the registered audio compensation delay filter."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"delay.vive": ("compensation_samples", "compensation_capacity", "compensation_row"),
         "frame.vive": ("compensation_frame",)}
FILTER = "--enable-filter=compensationdelay"
COMPONENTS = (FILTER, "--enable-filter=asetnsamples,asendcmd,aresample,ametadata",
              "--enable-demuxer=pcm_f64le", "--enable-decoder=pcm_f64le",
              "--enable-encoder=pcm_f64le", "--enable-muxer=pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False, ROOTS,
                                "compensationdelay.h", "VIVE_COMPENSATIONDELAY_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
