"""Build the MPEG-TS Dolby Vision program descriptor in the registered demuxer."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("dovi_ts_descriptor",)
FLAGS = ("--enable-demuxer=mpegts,mov", "--enable-decoder=hevc,aac",
         "--enable-parser=hevc,aac", "--enable-muxer=framecrc,framemd5")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_dovi_ts.h", "dovi_ts_adapter.h"):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parent / "dovi_isom/record_projection.h", out / "record_projection.h")
    src = HERE / "descriptor.vive"
    return archive_exports(out, native, runtime, cc, "vive_dovi_ts.h", "libvive_dovi_ts.a",
                           [(src, ROOTS, (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
