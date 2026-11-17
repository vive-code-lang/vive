"""Build FFmpeg's registered stereo pulsation filter with checked DSP."""
from pathlib import Path
from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
ROOTS = {"oscillator.vive": ("pulsator_frequency", "pulsator_samples"),
         "frame.vive": ("pulsator_formats", "pulsator_frame")}
FILTER = "--enable-filter=apulsator"
PCM = "pcm_f64le"
COMPONENTS = (FILTER, "--enable-filter=aformat,aresample,asetnsamples,asplit,anullsink",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    groups = [(HERE / module, names, (HERE / module,)) for module, names in ROOTS.items()]
    return filter_library(HERE, out, native, cc, runtime, groups,
                          ("pulsator.h", "pulsator_adapter.h"), flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
