"""Build the registered FFmpeg audio decorrelator."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = ("decorrelate_stage", "decorrelate_config", "decorrelate_slice", "decorrelate_frame", "decorrelate_uninit")
PCM = "pcm_f64le"
COMPONENTS = ("--enable-filter=adecorrelate,aformat,aresample,asetnsamples,asendcmd",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")


def library(out, native, cc, runtime, flags=()):
    include = out / HERE.name
    include.mkdir(exist_ok=True, parents=True)
    for header in ("decorrelate.h", "decorrelate_adapter.h"):
        shutil.copyfile(HERE / header, include / header)
    source = HERE / "decorrelate.vive"
    return archive_exports(out, native, runtime, cc, "decorrelate/decorrelate.h",
                           "libvive_decorrelate.a", [(source, ROOTS, (source,))],
                           (*flags, "-fno-fast-math", "-ffp-contract=on", "-fno-math-errno"))


if __name__ == "__main__":
    def registered_library(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, registered_library, version3=False, programs=("ffmpeg",))
