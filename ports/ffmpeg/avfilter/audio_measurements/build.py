"""Build FFmpeg's registered audio silence and volume measurements."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "volume": ("volumedetect_row", "volumedetect_frame", "volumedetect_report"),
    "silence": ("silence_config", "silence_mask", "silence_frame", "silence_flush"),
}
FILTERS = "--enable-filter=volumedetect,silencedetect"
PCM = "pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le"
COMPONENTS = (FILTERS, "--enable-filter=ametadata,aformat,asetnsamples,asetpts,aresample",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def build_library(out, core, native, cc, flags, local):
    include = out / HERE.name
    include.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, include / header.name)
    f64 = core / "std/ambient_f64.vive"
    convert = core / "std/native/float_to_int.vive"
    precision = {"volume": (f64,), "silence": (f64, core / "std/ambient_f32.vive", convert)}
    groups = [(HERE / f"{name}.vive", roots, (HERE / f"{name}.vive", *precision[name]))
              for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "audio_measurements/measurements.h",
                           "libvive_audio_measurements.a", groups, (*flags, "-fno-fast-math"),
                           asm_modules={HERE / "silence.vive": (HERE / "silence.vive", convert)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
