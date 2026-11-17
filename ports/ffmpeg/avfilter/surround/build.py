"""Build the registered FFmpeg spatial surround upmixer."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "setup.vive": ("surround_setup_init", "surround_setup_link", "surround_setup_command",
                   "surround_setup_uninit", "surround_setup_levels", "surround_setup_spread"),
    "window.vive": ("surround_hop", "surround_cutoff", "surround_window",
                    "surround_analysis_window", "surround_synthesis_window"),
    "frames.vive": ("surround_activate", "surround_slice"),
    "spectrum.vive": ("surround_analyze", "surround_synthesize"),
}
FILTERS = "--enable-filter=surround"
FLAGS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asendcmd",
         "--enable-demuxer=pcm_f32le", "--enable-decoder=pcm_f32le",
         "--enable-encoder=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = []
    for name, names in ROOTS.items():
        module = HERE / name
        grants = (HERE / "geometry.vive",) if name == "spectrum.vive" else (module,)
        groups.append((module, names, grants))
    return archive_exports(out, native, core / "runtime", cc, "surround.h",
                           "libvive_surround.a", groups, (*flags, "-O3"))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
