"""Build the registered audio exciter and its checked filter cascade."""
from pathlib import Path
from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
ROOTS = {"coefficients.vive": ("exciter_coefficients",), "distortion.vive": ("exciter_samples",),
         "frame.vive": ("exciter_frame", "exciter_setup", "exciter_command")}
FILTER = "--enable-filter=aexciter"
PCM = "pcm_f64le"
COMPONENTS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asendcmd",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    deps = {"distortion.vive": (HERE / "coefficients.vive", HERE.parent / "biquads/sections.vive"),
            "frame.vive": (HERE.parent / "transform_frame.vive",)}
    groups = [(HERE / module, names, (HERE / module, *deps.get(module, ()))) for module, names in ROOTS.items()]
    return filter_library(HERE, out, native, cc, runtime, groups, ("exciter.h", "exciter_adapter.h"), flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
