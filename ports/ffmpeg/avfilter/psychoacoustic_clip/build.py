"""Build the registered FFT-based psychoacoustic clipper."""
from pathlib import Path
from avfilter.registered_build import filter_library
HERE = Path(__file__).resolve().parent
ROOTS = {
    "tables.vive": ("psy_window", "psy_margins", "psy_spread"),
    "process.vive": ("psy_prepare", "psy_real_to_complex", "psy_complex_to_real", "psy_mask",
                     "psy_limit", "psy_clip", "psy_peak", "psy_mask_shift", "psy_finish"),
    "frame.vive": ("psy_setup", "psy_destroy", "psy_slice", "psy_activate"),
}
FILTER = "--enable-filter=apsyclip"
PCM = "pcm_f32le"
COMPONENTS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asendcmd", "--enable-demuxer=" + PCM,
              "--enable-decoder=" + PCM, "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    shared = (HERE.parent / "spectral_dynamics/dynamics.vive", HERE.parent / "analysis_window.vive")
    groups = [(HERE / name, names, (HERE / name, *shared)) for name, names in ROOTS.items()]
    return filter_library(HERE, out, native, cc, runtime, groups,
                          ("psychoacoustic_clip.h", "clip_adapter.h"), flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
