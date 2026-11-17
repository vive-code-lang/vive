"""Build FFmpeg's registered dialogue enhancement filter."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTER = "--enable-filter=dialoguenhance"
ROOTS = {
    "spectrum.vive": tuple(f"dialogue_{stage}{bits}" for stage in ("window", "analysis", "spectrum", "synthesis")
                           for bits in (32, 64)),
    "frame.vive": ("dialogue_config", "dialogue_activate", "dialogue_close"),
}
OPTIONS = (FILTER, "--enable-filter=aformat,asetnsamples,asetpts,aresample,asendcmd",
           "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
           "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False, ROOTS,
                                "dialoguenhance.h", "VIVE_DIALOGUENHANCE_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, programs=("ffmpeg",), version3=False)
