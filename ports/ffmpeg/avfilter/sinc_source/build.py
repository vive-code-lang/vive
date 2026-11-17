"""Build FFmpeg's registered Kaiser-windowed sinc impulse source."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTER = "--enable-filter=sinc"
COMPONENTS = (FILTER, "--enable-filter=aformat,aresample", "--enable-encoder=pcm_f32le",
              "--enable-decoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")
ROOTS = {
    "stream.vive": ("sincsrc_activate", "sincsrc_formats", "sincsrc_copy"),
    "design.vive": ("sinc_plan", "sinc_taps", "sinc_combine", "sinc_sizes"),
    "phase.vive": ("sinc_phase", "sinc_extract"),
}


def build_library(out, core, native, cc, flags, local):
    out.mkdir(exist_ok=True, parents=True)
    for header in (*HERE.glob("*.h"), *(HERE.parent / "fir_sources").glob("vive_fir_*.h")):
        shutil.copyfile(header, out / header.name)
    conversion = core / "std/native/float_to_int.vive"
    groups = []
    for file, names in ROOTS.items():
        module = HERE / file
        grants = (module, conversion) if file == "design.vive" else (module,)
        groups.append((module, names, grants))
    return archive_exports(out, native, core / "runtime", cc, "sinc_source.h",
                           "libvive_sinc_source.a", groups,
                           ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules={HERE / "design.vive": (conversion,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library,
                            programs=("ffmpeg",), version3=False)
