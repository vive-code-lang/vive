"""Build the registered FFmpeg infinite impulse response filter."""
import os
from pathlib import Path
from shutil import copyfile
import subprocess

from avutil.local_exports import archive_exports
from bsf import annexb_build
from upstream.build import prepare

HERE = Path(__file__).resolve().parent
ROOTS = {
    "options.vive": ("iir_options", "iir_values"),
    "coordinates.vive": ("iir_coordinates", "iir_unstable", "iir_bilinear", "iir_scale"),
    "setup.vive": ("iir_setup",),
    "frame.vive": ("iir_frame", "iir_render", "iir_deliver"),
    "samples.vive": ("aiir_direct_row", "aiir_lattice_row", "aiir_sos_row"),
    "decompose.vive": ("iir_normalize", "iir_transfer", "iir_sections", "iir_parallel"),
    "response.vive": ("iir_response_layout", "iir_response_plot", "iir_response_labels"),
}
FILTER = "--enable-filter=aiir"
FIXES = ("response-width.patch", "parallel-quantization.patch")
PCM = "pcm_f64le,pcm_f32le,pcm_s16le,pcm_s32le"
FLAGS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asplit,anullsink,nullsink",
         "--enable-demuxer=wav," + PCM, "--enable-decoder=" + PCM, "--enable-encoder=rawvideo," + PCM,
         "--enable-muxer=framecrc,rawvideo," + PCM)


def build_library(out, core, native, cc, flags, local):
    headers = out / "vive_iir"
    headers.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, headers / header.name)
    convert = core / "std/native/float_to_int.vive"
    extra = {"frame.vive": (HERE.parent / "transform_frame.vive",),
             "samples.vive": (HERE.parent / "biquads/sections.vive", convert)}
    groups = [(HERE / name, roots, (HERE / name, *extra.get(name, ()))) for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "vive_iir/iir.h", "libvive_iir.a",
                           groups, (*flags, "-O3", "-fno-math-errno"),
                           asm_modules={HERE / "samples.vive": (convert,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    source = args.out.resolve() / ("src-" + args.mode)
    source.parent.mkdir(parents=True, exist_ok=True)
    prepare(source, args.archive.resolve())
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(source.parent)}
    for name in FIXES:
        fix = HERE / name
        if subprocess.run(["git", "apply", "--reverse", "--check", fix], cwd=source, env=env, capture_output=True).returncode:
            subprocess.run(["git", "apply", fix], cwd=source, env=env, check=True)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
