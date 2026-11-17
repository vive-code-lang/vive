"""Build the registered FFmpeg waveform-similarity audio tempo filter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "filter": ("tempo_config", "tempo_release", "tempo_frame", "tempo_request"),
    "state": ("tempo_origin",),
    "dsp": ("tempo_hann", "tempo_downmix", "tempo_product", "tempo_peak", "tempo_blend"),
}
PCM = "pcm_u8,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
COMPONENTS = ("--enable-filter=atempo,asetnsamples,asetpts,asendcmd,aformat,aresample",
              "--enable-demuxer=" + PCM + ",wav", "--enable-muxer=" + PCM + ",wav,framecrc",
              "--enable-decoder=" + PCM, "--enable-encoder=" + PCM)


def build_library(out, core, native, cc, flags, local):
    include = out / "tempo"
    include.mkdir(parents=True, exist_ok=True)
    for h in HERE.glob("*.h"):
        shutil.copyfile(h, include / h.name)
    f64, f32 = (core / f"std/ambient_{t}.vive" for t in ("f64", "f32"))
    convert = core / "std/native/float_to_int.vive"
    frame, dsp = (HERE / f"{name}.vive" for name in ("filter", "dsp"))
    groups = [(frame, ROOTS["filter"], (frame, HERE/"stream.vive", f64)),
              (HERE/"state.vive", ROOTS["state"], ()), (dsp, ROOTS["dsp"], (dsp, f32, f64, convert))]
    return archive_exports(out, native, core/"runtime", cc, "tempo/tempo.h", "libvive_atempo.a",
                           groups, ("-O3", "-fno-fast-math", *flags), asm_modules={dsp: (convert,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",), feature="atempo")
