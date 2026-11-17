"""Build the registered audio crystalizer filter."""
from pathlib import Path

from avfilter.registered_build import filter_library

HERE = Path(__file__).resolve().parent
ROOTS = {"samples.vive": ("crystalizer_f32", "crystalizer_f64"),
         "frame.vive": ("crystalizer_frame", "crystalizer_slice")}
PCM = "pcm_f32le,pcm_f64le"
COMPONENTS = ("--enable-filter=crystalizer,aformat,aresample,asetnsamples,asendcmd,asplit,anullsink",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    groups = [(HERE / module, roots, (HERE / module,)) for module, roots in ROOTS.items()]
    return filter_library(HERE, out, native, cc, runtime, groups,
                          ("crystalizer.h", "crystalizer_adapter.h"), flags)


if __name__ == "__main__":
    from bsf import annexb_build

    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
