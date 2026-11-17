"""Build the checked parametric multiband equalizer and its response display."""
import os
from pathlib import Path
from shutil import copyfile
import subprocess

from avutil.local_exports import archive_exports
from bsf import annexb_build
from upstream.build import prepare

HERE = Path(__file__).resolve().parent
ROOTS = {"bands.vive": ("eq_edit",), "samples.vive": ("eq_band_samples",),
         "options.vive": ("eq_configure", "eq_command"), "frame.vive": ("eq_frame", "eq_slice"),
         "curve.vive": ("eq_curve",)}
FILTER = "--enable-filter=anequalizer"
FLAGS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asendcmd,anullsink,nullsink",
         "--enable-demuxer=wav,pcm_f64le", "--enable-decoder=pcm_f64le,pcm_s16le",
         "--enable-encoder=pcm_f64le,pcm_s16le,rawvideo", "--enable-muxer=pcm_f64le,framecrc,rawvideo")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = []
    convert = core / "std/native/float_to_int.vive"
    for name, roots in ROOTS.items():
        source = HERE / name
        grants = (source, HERE / "coefficients.vive", HERE / "sections.vive") if name == "bands.vive" else (source,)
        if name == "curve.vive":
            grants = (source, convert)
        groups.append((source, roots, grants))
    return archive_exports(out, native, core / "runtime", cc, "parametric_eq.h", "libvive_parametric_eq.a",
                           groups, (*flags, "-O3", "-fno-math-errno"),
                           asm_modules={HERE / "curve.vive": (convert,)})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    source = args.out.resolve() / ("src-" + args.mode)
    source.parent.mkdir(parents=True, exist_ok=True)
    prepare(source, args.archive.resolve())
    fix = HERE / "response-format.patch"
    env = os.environ | {"GIT_CEILING_DIRECTORIES": str(source.parent)}
    if subprocess.run(["git", "apply", "--reverse", "--check", fix], cwd=source, env=env, capture_output=True).returncode:
        subprocess.run(["git", "apply", fix], cwd=source, env=env, check=True)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
