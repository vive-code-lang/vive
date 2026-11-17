"""Build FFmpeg decoder frame custody and progress scheduling."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

SOURCE = HERE / "threadframe.vive"
COMMON = ("thread_frame_transfer", "thread_frame_release", "thread_frame_direct")
THREADED = ("thread_frame_progress", "thread_frame_startable", "thread_frame_get",
            "thread_frame_get_ext", "thread_frame_finish", "thread_frame_async")
FLAGS = ("--enable-parser=h264,hevc,vvc,vp8,vp9,mpegvideo", "--enable-decoder=h264,hevc,vvc,vp8,vp9,mpeg2video",
         "--enable-demuxer=h264,hevc,vvc,ivf,matroska,mpegvideo,mpegps,mpegts,mov", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_threadframe.h"
    shutil.copyfile(HERE / header, out / header)
    for adapter, macro, exports in (("threadframe_adapter.h", "VIVE_THREADFRAME_LOCAL", COMMON),
                                    ("threadprogress_adapter.h", "VIVE_THREADPROGRESS_LOCAL", THREADED)):
        shutil.copyfile(HERE / adapter, out / adapter)
        if local_exports:
            embed_exports(out / adapter, native, core / "runtime", macro, header, [(SOURCE, exports, True)])
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_threadframe.a",
                           [(SOURCE, COMMON + THREADED, (SOURCE,))], cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
