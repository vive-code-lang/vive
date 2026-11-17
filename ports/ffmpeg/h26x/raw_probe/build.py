"""Build the original raw AVC, HEVC and VVC demuxer probes."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

AVC = ("avc_raw_probe",)
WIDE = ("h26x_wide_raw_probe",)
FLAGS = ("--enable-demuxer=h264,hevc,vvc", "--enable-parser=h264,hevc,vvc",
         "--enable-decoder=h264,hevc,vvc", "--enable-muxer=rawvideo,framecrc,framemd5")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_h26x_raw_probe.h"
    copyfile(HERE / header, out / header)
    return archive_exports(out, native, runtime, cc, header, "libvive_raw_probe.a",
                           [(HERE / "annexb.vive", (*AVC, *WIDE), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
