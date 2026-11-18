"""Build the registered spectral dynamic range controller."""
from pathlib import Path
from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
ROOTS = {"dynamics.vive": ("adrc_prepare", "adrc_spectrum", "adrc_reconstruct", "adrc_window"),
         "frame.vive": ("adrc_setup", "adrc_command", "adrc_slice", "adrc_activate", "adrc_destroy")}
FILTER = "--enable-filter=adrc"
PCM = "pcm_f32le"
COMPONENTS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asendcmd", "--enable-demuxer=" + PCM,
              "--enable-decoder=" + PCM, "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    dsp, frame = HERE / "dynamics.vive", HERE / "frame.vive"
    window = HERE.parent / "analysis_window.vive"
    groups = [(dsp, ROOTS[dsp.name], (dsp, window)), (frame, ROOTS[frame.name], (frame, dsp, window))]
    return filter_library(HERE, out, native, cc, runtime, groups, ("spectral_dynamics.h", "adrc_adapter.h"), flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
