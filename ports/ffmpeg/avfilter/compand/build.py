"""Build the checked companding filters and their shared transfer curve."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"curve.vive": ("compand_curve", "compand_items"),
         "single_setup.vive": ("compand_config", "compand_settings"),
         "single_frames.vive": ("compand_init", "compand_frame", "compand_request", "compand_uninit"),
         "samples.vive": ("compand_row", "compand_drain_row"),
         "multi/setup.vive": ("mcompand_config",),
         "multi/frame.vive": ("mcompand_frame", "mcompand_uninit"),
         "multi/samples.vive": ("mcompand_samples", "mcompand_accumulate"),
         "multi/crossover.vive": ("mcompand_coefficients", "mcompand_crossover")}
FILTERS = "--enable-filter=compand,mcompand"
OPTIONS = (FILTERS, "--enable-filter=aresample,aformat,asetnsamples,asetpts,asettb,asplit,anull",
           "--enable-demuxer=pcm_f64le,pcm_s16le,wav", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-muxer=pcm_f64le,pcm_s16le,wav,framecrc", "--enable-encoder=pcm_f64le,pcm_s16le,rawvideo")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    multiband = out / "compand/multi"
    multiband.mkdir(parents=True, exist_ok=True)
    for header in (HERE / "multi").glob("*.h"):
        shutil.copyfile(header, multiband / header.name)
    curve = HERE / "curve.vive"
    ambient = core / "std/ambient_f64.vive"
    groups = [(HERE / source, names, tuple(dict.fromkeys((HERE / source, curve, ambient))))
              for source, names in ROOTS.items()]
    archive = archive_exports(out, native, core / "runtime", cc, "vive_compand.h", "libvive_compand.a",
                              groups, ("-O3", "-fno-fast-math", *flags))
    workers = out / "compand_workers"
    workers.mkdir(exist_ok=True)
    for f in (core / "runtime").glob("*.h"):
        shutil.copyfile(f, workers / f.name)
    for names in ROOTS.values():
        for name in names:
            shutil.copyfile(out / (name + ".c"), workers / (name + ".c"))
    return archive


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
