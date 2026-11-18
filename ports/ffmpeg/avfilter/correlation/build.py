"""Build the registered FFmpeg audio cross-correlation filter."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"frames.vive": ("correlation_open", "correlation_close", "correlation_activate"),
         "window.vive": ("correlation_row",)}
FILTERS = "--enable-filter=axcorrelate"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,asetpts,aresample",
              "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("correlation.h", "correlation_adapter.h"):
        copyfile(HERE / name, out / name)
    groups = [(HERE / file, names, (HERE / file,)) for file, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "correlation.h", "libvive_correlation.a",
                           groups, ("-O3", "-fno-fast-math", "-fno-math-errno", "-fno-signed-zeros", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
