"""Build the registered VirtualBass stereo-to-2.1 filter."""
from pathlib import Path
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"bass.vive": ("virtualbass_coefficients", "virtualbass_samples"),
         "filter.vive": ("virtualbass_formats", "virtualbass_frame")}
FILTER = "--enable-filter=virtualbass"
OPTIONS = (FILTER, "--enable-filter=aformat,asetnsamples,aresample,asendcmd",
           "--enable-demuxer=pcm_f64le", "--enable-decoder=pcm_f64le",
           "--enable-encoder=pcm_f64le", "--enable-muxer=pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False,
                                ROOTS, "virtualbass.h", "VIVE_VIRTUALBASS_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False,
                            programs=("ffmpeg",))
