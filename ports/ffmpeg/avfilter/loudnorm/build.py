"""Build registered EBU R128 loudness normalization from its checked workers."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"control.vive": ("loudnorm_init", "loudnorm_config"),
         "frame.vive": ("loudnorm_activate", "loudnorm_formats", "loudnorm_uninit"),
         "render.vive": ("loudnorm_render",),
         "windows.vive": ("loudnorm_history_frame",)}
TRUST = {"control.vive": ("control.vive",),
         "frame.vive": ("frame.vive", "control.vive", "report.vive"),
         "render.vive": ("windows.vive", "peak.vive", "control.vive"),
         "windows.vive": ()}
FILTERS = "--enable-filter=loudnorm"
OPTIONS = (FILTERS, "--enable-filter=aresample,aformat,asetnsamples,asetpts,asettb,asplit,anull",
           "--enable-demuxer=pcm_f64le,pcm_s16le,wav", "--enable-decoder=pcm_f64le,pcm_s16le",
           "--enable-encoder=pcm_f64le,pcm_s16le,rawvideo",
           "--enable-muxer=pcm_f64le,pcm_s16le,wav,framecrc,null")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    groups = [(HERE / source, roots, (*(HERE / module for module in TRUST[source]), core / "std/ambient_f64.vive"))
              for source, roots in ROOTS.items()]
    archive = archive_exports(out, native, core / "runtime", cc, "vive_loudnorm.h",
                              "libvive_loudnorm.a", groups, ("-O3", "-fno-fast-math", *flags))
    workers = out / "loudnorm_workers"
    workers.mkdir(exist_ok=True)
    for header in (core / "runtime").glob("*.h"):
        shutil.copyfile(header, workers / header.name)
    for roots in ROOTS.values():
        for root in roots:
            shutil.copyfile(out / (root + ".c"), workers / (root + ".c"))
    return archive


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
