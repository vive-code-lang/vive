"""Build the checked FFmpeg frequency and phase shifters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"coefficients.vive": ("shift_coefficients",), "samples.vive": ("shift_f32", "shift_f64"),
         "frames.vive": ("shift_prepare", "shift_frame", "shift_process", "shift_slice")}
FILTERS = "--enable-filter=afreqshift,aphaseshift"
FLAGS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asplit,anullsink,asendcmd",
         "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
         "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / name, roots, (HERE / name, HERE.parent / "transform_frame.vive")
               if name == "frames.vive" else (HERE / name,)) for name, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "frequency_shift.h",
                           "libvive_frequency_shift.a", groups, (*flags, "-O3", "-fno-math-errno"))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
