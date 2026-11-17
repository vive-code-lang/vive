"""Build the registered FFmpeg aeval and aevalsrc expression filters."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "expressions.vive": ("expression_cleanup", "expression_list", "expression_init", "expression_input",
                         "expression_formats"),
    "samples.vive": ("expression_state", "expression_samples", "expression_value"),
    "frames.vive": ("expression_filter", "expression_source"),
}
FILTERS = "--enable-filter=aevalsrc,aeval"
COMPONENTS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asetpts",
              "--enable-demuxer=pcm_f64le", "--enable-decoder=pcm_f64le",
              "--enable-encoder=pcm_f64le,pcm_s16le", "--enable-muxer=pcm_f64le,pcm_s16le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    groups = [(HERE / file, names, (HERE / file,)) for file, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "expression_audio.h",
                           "libvive_expression_audio.a", groups, ("-O3", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
