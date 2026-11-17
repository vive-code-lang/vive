"""Build FFmpeg's registered audio emphasis filter."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"design.vive": ("emphasis_design",), "samples.vive": ("emphasis_plane",),
         "frame.vive": ("emphasis_config", "emphasis_command", "emphasis_frame", "emphasis_slice")}
FILTER = "--enable-filter=aemphasis"
FLAGS = (FILTER, "--enable-filter=aresample,aformat,asetnsamples,asendcmd,asplit,anullsink",
         "--enable-demuxer=pcm_f64le,pcm_f32le,wav", "--enable-decoder=pcm_f64le,pcm_f32le,pcm_s16le",
         "--enable-encoder=pcm_f64le,pcm_s16le", "--enable-muxer=pcm_f64le,framecrc,wav")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = [(HERE / source, roots, (HERE / source, HERE.parent / "transform_frame.vive")
               if source == "frame.vive" else (HERE / source,)) for source, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "emphasis.h", "libvive_emphasis.a",
                           groups, ("-O3", "-fno-math-errno", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
