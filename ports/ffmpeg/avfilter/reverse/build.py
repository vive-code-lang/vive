"""Build the checked audio and video clip reversal filters in FFmpeg."""
from pathlib import Path
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"timeline.vive": ("reverse_init", "reverse_push", "reverse_request", "reverse_uninit"),
         "samples.vive": ("reverse_samples",)}
FILTERS = "--enable-filter=reverse,areverse"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,aresample,asetpts,setpts,format",
              "--enable-demuxer=pcm_s16le,rawvideo", "--enable-decoder=pcm_s16le,rawvideo",
              "--enable-muxer=pcm_s16le,rawvideo,framecrc", "--enable-encoder=pcm_s16le,rawvideo")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False, ROOTS,
                                "vive_reverse.h", "VIVE_REVERSE_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
