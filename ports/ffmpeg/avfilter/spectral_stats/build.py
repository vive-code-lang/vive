"""Build the registered audio spectrum measurements."""
from pathlib import Path

from avfilter.registered_build import filter_library
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {
    "spectrum": ("spectral_stats_window", "spectral_stats_prepare", "spectral_stats_analyze", "spectral_stats_report"),
    "frame": ("spectral_stats_config", "spectral_stats_uninit", "spectral_stats_slice", "spectral_stats_activate"),
}
FILTER = "--enable-filter=aspectralstats"
OPTIONS = (FILTER, "--enable-filter=ametadata,aresample,aformat,asetnsamples",
           "--enable-encoder=pcm_f32le", "--enable-decoder=pcm_f32le",
           "--enable-demuxer=pcm_f32le", "--enable-muxer=pcm_f32le,framecrc")


def library(out, native, cc, runtime, flags=()):
    spectrum = HERE / "spectrum.vive"
    frame = HERE / "frame.vive"
    deps = (HERE / "metrics.vive", HERE.parent / "analysis_window.vive", HERE.parent / "fir_sources/window.vive",
            HERE.parents[1] / "avutil/bessel/bessel.vive")
    groups = [(spectrum, ROOTS["spectrum"], (spectrum, *deps)), (frame, ROOTS["frame"], (frame,))]
    return filter_library(HERE, out, native, cc, runtime, groups, ("spectral_stats.h", "adapter.h"), flags)


if __name__ == "__main__":
    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, OPTIONS, registered_library, version3=False, programs=("ffmpeg",))
