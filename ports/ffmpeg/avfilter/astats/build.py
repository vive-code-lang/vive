"""Build the registered FFmpeg audio time-domain statistics filter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "state": ("astats_reset",),
    "samples": ("astats_samples",),
    "frame": ("astats_config", "astats_reset_graph", "astats_slice", "astats_frame"),
    "report": ("astats_report",),
}
PCM = "pcm_s16le,pcm_s32le,pcm_s64le,pcm_f32le,pcm_f64le"
COMPONENTS = ("--enable-filter=astats,ametadata,aformat,asetnsamples,asetpts,aresample",
              "--enable-demuxer=wav,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le",
              "--enable-decoder=" + PCM, "--enable-encoder=" + PCM,
              "--enable-muxer=wav,framecrc,pcm_s16le,pcm_s32le,pcm_f32le,pcm_f64le")


def build_library(out, core, native, cc, flags, local):
    include = out / "astats"
    include.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, include / header.name)
    f64, f32 = (core / f"std/ambient_{precision}.vive" for precision in ("f64", "f32"))
    convert = core / "std/native/float_to_int.vive"
    math = HERE / "math.vive"
    groups = []
    asm = {}
    for module, names in ROOTS.items():
        source = HERE / f"{module}.vive"
        grants = () if module == "state" else (source, math, f64, f32, convert)
        if module in ("samples", "report"):
            grants += (HERE / "window.vive",)
        groups.append((source, names, grants))
        if module in ("samples", "report"):
            asm[source] = (convert,)
    return archive_exports(out, native, core / "runtime", cc, "astats/astats.h", "libvive_astats.a",
                           groups, (*flags, "-fno-fast-math"), asm_modules=asm)


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
