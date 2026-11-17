"""Build the Dolby Vision container record reader and writer at their FFmpeg entry points."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("dovi_isom_tag", "dovi_isom_read", "dovi_isom_write")
FLAGS = ("--enable-muxer=mov,mp4,matroska,framecrc,framemd5", "--enable-demuxer=mov,matroska",
         "--enable-decoder=hevc,aac", "--enable-parser=hevc,aac", "--enable-bsf=hevc_mp4toannexb")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_dovi_isom.h", "vive_dovi_isom_adapter.h", "record_projection.h"):
        copyfile(HERE / name, out / name)
    src = HERE / "record.vive"
    return archive_exports(out, native, runtime, cc, "vive_dovi_isom.h", "libvive_dovi_isom.a",
                           [(src, ROOTS, (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    (args.out / args.mode / "fftools/resources").mkdir(parents=True, exist_ok=True)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
