"""Build AVC frame-thread context handoff."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import annexb_build

CALLERS = {"threads.vive": ("avc_thread_update", "avc_thread_user", "avc_thread_bytes")}
FLAGS = ("--enable-parser=h264", "--enable-decoder=h264", "--enable-demuxer=h264,mov,mpegts",
         "--enable-encoder=rawvideo", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, flags=(), local=False):
    groups = {"threads.vive": (*CALLERS["threads.vive"], "avc_thread_rebase")}
    return annexb_build.library(HERE, out, core, native, cc, flags, local, groups,
                                "vive_avc_threads.h", "VIVE_AVC_THREADS_LOCAL")


if __name__ == "__main__":
    opts = annexb_build.options(HERE, __doc__)
    annexb_build.registered(opts, HERE, FLAGS, library, unit="h264_slice", groups=CALLERS, version3=False)
