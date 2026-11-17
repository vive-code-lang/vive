"""Build the optional FFmpeg Rubber Band filter with the native stretcher SDK."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTER = "--enable-filter=rubberband"
COMPONENTS = ("--enable-gpl", "--enable-librubberband", FILTER,
              "--enable-filter=aformat,aresample,asetnsamples,asetpts,asettb,asendcmd,atrim",
              "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le", "--enable-encoder=pcm_f32le",
              "--enable-muxer=pcm_f32le,framecrc")
ROOTS = {"state.vive": ("rubberband_options", "rubberband_config", "rubberband_command", "rubberband_close"),
         "frames.vive": ("rubberband_activate",)}


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, out / header.name)
    groups = [(HERE / file, roots, (HERE / file,)) for file, roots in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "rubberband_host.h",
                           "libvive_rubberband_host.a", groups, ("-O3", "-fno-math-errno", "-fno-signed-zeros", *flags))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, feature="rubberband-host",
                            programs=("ffmpeg",), version3=False)
