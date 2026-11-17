"""Build FFmpeg's registered audio panning filter with Surface policy and native swresample."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "parse.vive": ("pan_init", "pan_pure"),
    "matrix.vive": ("pan_config",),
    "frame.vive": ("pan_frame", "pan_formats", "pan_uninit"),
}
OPTIONS = ("--enable-filter=pan,aformat,aresample,asetnsamples",
           "--enable-demuxer=pcm_s16le,wav", "--enable-muxer=pcm_s16le,wav,framecrc",
           "--enable-decoder=pcm_s16le", "--enable-encoder=pcm_s16le")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, (*flags, "-fno-fast-math"),
                                False, ROOTS, "vive_pan.h", "VIVE_PAN_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False,
                            programs=("ffmpeg",))
