"""Build the registered FFmpeg dynamic audio smoother."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("dynamic_smooth_row", "dynamic_smooth_frame")
PCM = "pcm_f64le"
COMPONENTS = ("--enable-filter=adynamicsmooth,aformat,aresample,asetnsamples,asendcmd",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    include = out / HERE.name
    include.mkdir(exist_ok=True, parents=True)
    for header in ("smooth.h", "smooth_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    source = HERE / "smooth.vive"
    return archive_exports(out, native, runtime, cc, "dynamic_smooth/smooth.h",
                           "libvive_dynamic_smooth.a", [(source, ROOTS, (source,))],
                           (*flags, "-fno-fast-math", "-ffp-contract=on", "-fno-math-errno"))


if __name__ == "__main__":
    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
