"""Build the registered FFmpeg dynamic-range meter."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("drmeter_config", "drmeter_row", "drmeter_frame", "drmeter_report")
FILTER = "--enable-filter=drmeter"
COMPONENTS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asetpts",
              "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le",
              "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le")


def build_library(out, core, native, cc, flags, local):
    include = out / HERE.name
    include.mkdir(exist_ok=True, parents=True)
    for name in ("meter.h", "meter_adapter.h"):
        shutil.copyfile(HERE / name, include / name)
    source = HERE / "meter.vive"
    convert = core / "std/native/float_to_int.vive"
    return archive_exports(out, native, core / "runtime", cc, "drmeter/meter.h",
                           "libvive_drmeter.a", [(source, ROOTS, (source, convert))],
                           (*flags, "-fno-fast-math", "-ffp-contract=on", "-fno-math-errno"),
                           asm_modules={source: (convert,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
