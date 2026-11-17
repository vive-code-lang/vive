"""Build FFmpeg's registered streaming and zero-phase headphone crossfeed."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"samples.vive": ("crossfeed_samples",), "frame.vive": ("crossfeed_activate",),
         "coefficients.vive": ("crossfeed_coefficients",), "setup.vive": ("crossfeed_setup",)}
FILTER = "--enable-filter=crossfeed"
OPTIONS = (FILTER, "--enable-filter=aformat,asetnsamples,asetpts,aresample,asendcmd",
           "--enable-demuxer=pcm_f64le,wav", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-encoder=pcm_f64le,pcm_s16le", "--enable-muxer=pcm_f64le,wav,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False, ROOTS,
                                "crossfeed.h", "VIVE_CROSSFEED_LOCAL",
                                extra_headers=(HERE / "crossfeed_frame_io.h",))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False,
                            programs=("ffmpeg",))
