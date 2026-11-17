"""Build the checked denormal noise generator in the registered FFmpeg filter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"noise.vive": ("denorm_row",), "frame.vive": ("denorm_frame", "denorm_slice")}
FILTERS = "--enable-filter=adenorm"
OPTIONS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asendcmd,asplit",
           "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
           "--enable-muxer=pcm_f32le,pcm_f64le,framecrc", "--enable-encoder=pcm_f32le,pcm_f64le")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_denorm.h", "denorm_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    groups = [(HERE / source, names, (HERE / source, core / "std/ambient_f32.vive"))
              for source, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "vive_denorm.h", "libvive_denorm.a",
                           groups, ("-O3", "-fno-fast-math", "-frounding-math", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, build_library, version3=False, programs=("ffmpeg",))
