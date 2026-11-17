"""Build FFmpeg's registered Bauer stereo filter, optionally using stock libbs2b."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"coefficients.vive": ("bauer_profile", "bauer_setup"), "samples.vive": ("bauer_pcm",),
         "frame.vive": ("bauer_frame",)}
FILTER = "--enable-filter=bs2b"
FORMATS = "pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
OPTIONS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asplit,anullsink",
           "--enable-demuxer=" + FORMATS, "--enable-decoder=" + FORMATS,
           "--enable-encoder=" + FORMATS, "--enable-muxer=" + FORMATS + ",framecrc")


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False, ROOTS,
                                "vive_bs2b.h", "VIVE_BS2B_LOCAL")


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    components = (*OPTIONS, "--enable-libbs2b") if args.mode == "stock" else OPTIONS
    annexb_build.registered(args, HERE, components, build_library, version3=False, programs=("ffmpeg",))
