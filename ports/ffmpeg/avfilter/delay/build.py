"""Build checked multichannel audio delay into the registered FFmpeg filter."""
from pathlib import Path

from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"ring.vive": ("adelay_row", "adelay_rearrange"),
         "frames.vive": ("adelay_activate", "adelay_uninit"),
         "options.vive": ("adelay_config", "adelay_command")}
PCM = ",".join("pcm_" + kind for kind in ("u8", "s16le", "s32le", "f32le", "f64le"))
FILTERS = "--enable-filter=adelay"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,aresample,asendcmd",
              "--enable-demuxer=wav," + PCM, "--enable-muxer=wav,framecrc," + PCM,
              "--enable-encoder=" + PCM, "--enable-decoder=" + PCM)


def build_library(out, core, native, cc, flags, local):
    return annexb_build.library(HERE, out, core, native, cc, flags, False,
                                ROOTS, "delay.h", "VIVE_DELAY_LOCAL",
                                extra_headers=(HERE / "delay_options.h", HERE / "delay_options_api.h"))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False,
                            programs=("ffmpeg",))
