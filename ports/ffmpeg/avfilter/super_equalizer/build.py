"""Build the registered FFmpeg 18-band FIR equalizer."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("super_eq_init", "super_eq_weights", "super_eq_kernels", "super_eq_mix", "super_eq_overlap", "super_eq_input", "super_eq_activate")
PCM = "pcm_f32le"
COMPONENTS = ("--enable-filter=superequalizer,aformat,aresample,asetnsamples",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    include = out / HERE.name
    include.mkdir(exist_ok=True, parents=True)
    for header in ("equalizer.h", "equalizer_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    source = HERE / "equalizer.vive"
    return archive_exports(out, native, runtime, cc, "super_equalizer/equalizer.h",
                           "libvive_super_equalizer.a", [(source, ROOTS, (source,))],
                           (*flags, "-O3", "-fno-fast-math", "-fno-signed-zeros", "-ffp-contract=on", "-fno-math-errno"))


if __name__ == "__main__":
    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
