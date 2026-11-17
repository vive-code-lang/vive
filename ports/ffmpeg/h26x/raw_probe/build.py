"""Build the registered raw video format probes in FFmpeg."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

AVC = ("avc_raw_probe",)
WIDE = ("h26x_wide_raw_probe",)
MPEG = ("mpeg_video_probe",)
VC1 = ("vc1_video_probe",)
H261 = ("h261_video_probe",)
H263 = ("h263_video_probe",)
M4V = ("mpeg4_video_probe",)
FLAGS = ("--enable-demuxer=h264,hevc,vvc,vc1,mpegvideo,mpegps,mpegts,mov,h261,h263,m4v", "--enable-parser=h264,hevc,vvc,vc1,mpegvideo,h261,h263,mpeg4video",
         "--enable-bsf=extract_extradata", "--enable-decoder=h264,hevc,vvc,vc1,mpeg1video,mpeg2video,h261,h263,mpeg4", "--enable-encoder=h261,h263", "--enable-muxer=rawvideo,framecrc,framemd5,h261,h263")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_h26x_raw_probe.h"
    copyfile(HERE / header, out / header)
    adapter = "vive_raw_video_probe_adapter.h"
    copyfile(HERE / adapter, out / adapter)
    return archive_exports(out, native, runtime, cc, header, "libvive_raw_probe.a",
                           [(HERE / "annexb.vive", (*AVC, *WIDE), ()),
                            (HERE / "startcodes.vive", (*MPEG, *VC1), ()),
                            (HERE / "pictures.vive", (*H261, *H263, *M4V), ())], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
