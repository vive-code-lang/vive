"""Build the registered normalized LMS and LMF audio filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"frames.vive": ("adaptive_formats", "adaptive_init", "adaptive_config", "adaptive_close",
                         "adaptive_slice", "adaptive_activate"),
         "samples.vive": ("adaptive_row",),
         "dot_profile.vive": ("adaptive_dot_profile",),
         "precision.vive": ("adaptive_mac_precision", "adaptive_mul_precision")}
FILTERS = "--enable-filter=anlms,anlmf"
COMPONENTS = (FILTERS, "--enable-filter=aformat,asetnsamples,asetpts,aresample,asendcmd",
              "--enable-demuxer=pcm_f32le,pcm_f64le", "--enable-decoder=pcm_f32le,pcm_f64le",
              "--enable-encoder=pcm_f32le,pcm_f64le", "--enable-muxer=pcm_f32le,pcm_f64le,framecrc")


def build_library(out, core, native, cc, flags, local):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("adaptive.h", "adaptive_adapter.h", "adaptive_samples.h", "adaptive_precision.h", "adaptive_dot.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "paired_frame_adapter.h", out / "paired_frame_adapter.h")
    dsp = HERE.parents[1] / "avutil/float_dsp"
    copyfile(dsp / "planar_cpu.h", out / "planar_cpu.h")
    grants = {"frames.vive": (HERE.parent / "paired_frames.vive",),
              "samples.vive": (dsp / "samples.vive", dsp / "dot.vive"),
              "dot_profile.vive": (dsp / "dot.vive",)}
    groups = [(HERE / file, names, (HERE / file, *grants.get(file, ()))) for file, names in ROOTS.items()]
    return archive_exports(out, native, core / "runtime", cc, "adaptive.h", "libvive_adaptive.a",
                           groups, ("-O3", "-fno-fast-math", "-fno-math-errno", "-fno-signed-zeros", *flags),
                           asm_modules={HERE / file: (dsp / "dot.vive", dsp / "arm.vive", dsp / "rvv.vive") for file in ("samples.vive", "dot_profile.vive")})


def library(out, native, cc, runtime):
    return build_library(out, runtime.parent, native, cc, (), False)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_library, version3=False, programs=("ffmpeg",))
