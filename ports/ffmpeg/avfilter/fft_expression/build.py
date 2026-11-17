"""Build the registered frequency-domain audio expression filter."""
from pathlib import Path
from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
ROOTS = {"spectrum.vive": ("spectral_prepare", "spectral_evaluate", "spectral_overlap", "spectral_window", "spectral_index"),
         "frame.vive": ("spectral_setup", "spectral_destroy", "spectral_slice", "spectral_activate")}
FILTER = "--enable-filter=afftfilt"
PCM = "pcm_f32le"
COMPONENTS = (FILTER, "--enable-filter=aresample,aformat,asetnsamples", "--enable-decoder=" + PCM,
              "--enable-demuxer=" + PCM, "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    spectrum = HERE / "spectrum.vive"
    convert = runtime.parent / "std/native/float_to_int.vive"
    deps = (HERE.parent / "analysis_window.vive", HERE.parent / "fir_sources/window.vive", HERE.parents[1] / "avutil/bessel/bessel.vive", convert)
    groups = [(spectrum, ROOTS["spectrum.vive"], (spectrum, *deps)),
              (HERE / "frame.vive", ROOTS["frame.vive"], (HERE / "frame.vive",))]
    return filter_library(HERE, out, native, cc, runtime, groups,
                          ("fft_expression.h", "fft_expression_adapter.h"), flags,
                          asm_modules={spectrum: (convert,)})


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
