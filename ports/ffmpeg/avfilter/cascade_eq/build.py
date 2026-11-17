"""Build FFmpeg's registered tilt, Butterworth cut, band-pass and band-stop filters."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
FILTERS = "--enable-filter=atilt,asubcut,asupercut,asuperpass,asuperstop"
PCM = "pcm_f32le,pcm_f64le"
COMPONENTS = (FILTERS, "--enable-filter=aformat,aresample,asetnsamples,asendcmd",
              "--enable-demuxer=" + PCM, "--enable-decoder=" + PCM,
              "--enable-encoder=" + PCM, "--enable-muxer=" + PCM + ",framecrc")
ROOTS = {kind: tuple("cascade_" + kind + "_" + s for s in ("config", "row_f32", "row_f64", "frame", "slice", "command"))
         for kind in ("cut", "tilt")}


def library(out, native, cc, runtime, flags=()):
    include = out / HERE.name
    include.mkdir(exist_ok=True, parents=True)
    for header in HERE.glob("*.h"):
        shutil.copyfile(header, include / header.name)
    groups = []
    for kind, roots in ROOTS.items():
        for file, entries in ((kind, roots[:1]), ("rows", roots[1:3]), ("frames", roots[3:])):
            src = HERE / (file + ".vive")
            groups.append((src, entries, (src,)))
    return archive_exports(out, native, runtime, cc, "cascade_eq/cascade.h", "libvive_cascade_eq.a", groups,
                           (*flags, "-O3", "-fno-fast-math", "-fno-signed-zeros", "-ffp-contract=on", "-fno-math-errno"))


if __name__ == "__main__":
    def build_registered(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, COMPONENTS, build_registered, version3=False, programs=("ffmpeg",))
