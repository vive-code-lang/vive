"""Build the checked FFmpeg stereo image processors."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"dsp.vive": ("extrastereo", "stereo_delay_size", "stereowiden"),
         "haas.vive": ("haas_capacity", "haas_delay", "haas_balance", "stereo_haas"),
         "frame.vive": ("stereo_frame",)}
FILTERS = "--enable-filter=extrastereo,stereowiden,haas"
FLAGS = (FILTERS, "--enable-filter=aformat,asetnsamples,aresample,asplit,anullsink,asendcmd",
         "--enable-demuxer=pcm_f32le,pcm_f64le,wav", "--enable-decoder=pcm_f32le,pcm_f64le,pcm_s16le",
         "--enable-encoder=pcm_f32le,pcm_f64le,pcm_s16le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc,wav")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("stereo_effects.h", "stereo_effects_adapter.h"):
        copyfile(HERE / name, out / name)
    dsp, haas, frame = (HERE / name for name in ("dsp.vive", "haas.vive", "frame.vive"))
    groups = [(dsp, ROOTS[dsp.name], (dsp, core / "std/ambient_f32.vive")),
              (haas, ROOTS[haas.name], (haas,)),
              (frame, ROOTS[frame.name], (frame,))]
    return archive_exports(out, native, core / "runtime", cc, "stereo_effects.h",
                           "libvive_stereo_effects.a", groups, (*flags, "-O3"))


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, build_library, programs=("ffmpeg",), version3=False)
