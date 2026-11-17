"""Register the checked audio echo filter in FFmpeg."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"options.vive": ("echo_slots", "echo_parse", "echo_validate", "echo_init"), "echo.vive": ("echo_config", "echo_row"), "stream.vive": ("echo_activate",)}
COMPONENTS = ("--enable-filter=aecho,asplit,anullsink,aformat,asetnsamples,aresample",
              "--enable-demuxer=wav,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-decoder=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-muxer=wav,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False, ROOTS,
                                "vive_echo.h", "VIVE_ECHO_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
