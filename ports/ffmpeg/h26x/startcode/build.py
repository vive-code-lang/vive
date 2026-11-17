"""Build FFmpeg's shared start-code scanner and registered codec parsers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

CANDIDATE = ("ff_start_candidate",)
ARM = ("ff_start_arm",)
SCAN = ("ff_start_code",)
FLAGS = ("--enable-demuxer=h264,mpegvideo,mpegps,mpegts,vc1,vc1t,mov,asf,matroska",
         "--enable-bsf=extract_extradata", "--enable-parser=h264,mpegvideo,vc1", "--enable-decoder=h264,mpeg1video,mpeg2video,vc1,vc1image,wmv3",
         "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, compiler, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    name = "vive_video_startcode.h"
    copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, name, "libvive_video_startcode.a",
                           [(HERE / "scan.vive", (*CANDIDATE, *SCAN), ()),
                            (HERE / "arm.vive", ARM, ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False, feature="video-startcode")
