"""Build the registered checked FFmpeg silenceremove filter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "filter": ("remove_init", "remove_config", "remove_storage", "remove_activate"),
    "trim": ("remove_stage",),
}
FILTER = "--enable-filter=silenceremove"
PCM = "pcm_f32le,pcm_f64le"
COMPONENTS = (FILTER, "--enable-filter=aformat,asetnsamples,asetpts,aresample,asendcmd,aevalsrc",
              "--enable-indev=lavfi", "--enable-demuxer=" + PCM,
              "--enable-decoder=" + PCM, "--enable-encoder=" + PCM + ",pcm_s16le",
              "--enable-muxer=" + PCM + ",framecrc")


def build_library(out, core, native, cc, flags, local):
    include = out / HERE.name
    include.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, include / header.name)
    groups = [(HERE / "filter.vive", ROOTS["filter"], (HERE / "filter.vive",)),
              (HERE / "trim.vive", ROOTS["trim"], (HERE / "detectors.vive", core / "std/ambient_f32.vive"))]
    return archive_exports(out, native, core / "runtime", cc, "silence_remove/remove.h",
                           "libvive_silence_remove.a", groups, (*flags, "-fno-fast-math"))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
