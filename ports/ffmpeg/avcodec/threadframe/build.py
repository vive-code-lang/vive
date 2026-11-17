"""Build the checked FFmpeg decoder worker pool, frame custody and progress."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

FRAME = HERE / "threadframe.vive"
WORKERS = HERE / "workers.vive"
CONTEXT = HERE / "context.vive"
LIFETIME = HERE / "lifetime.vive"
SIGNAL = HERE.parent / "progressframe/signal.vive"
COMMON = ("thread_frame_transfer", "thread_frame_release", "thread_frame_direct")
SCHEDULER = (
    (FRAME, ("thread_frame_progress", "thread_frame_startable", "thread_frame_get",
             "thread_frame_get_ext", "thread_frame_finish"), (FRAME, SIGNAL)),
    (WORKERS, ("thread_worker_loop", "thread_worker_receive", "thread_worker_flush",
               "thread_worker_packet", "thread_worker_sync_ref"), (WORKERS, CONTEXT, FRAME, SIGNAL)),
    (CONTEXT, ("thread_context_copy",), (CONTEXT,)),
    (LIFETIME, ("thread_workers_init", "thread_workers_free"), (LIFETIME, WORKERS, CONTEXT, FRAME, SIGNAL)),
)
THREADED = tuple(name for _, names, _ in SCHEDULER for name in names)
FLAGS = ("--enable-parser=h264,hevc,vvc,vp8,vp9,mpegvideo", "--enable-decoder=h264,hevc,vvc,vp8,vp9,mpeg2video",
         "--enable-demuxer=h264,hevc,vvc,ivf,matroska,mpegvideo,mpegps,mpegts,mov", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_threadframe.h"
    for name in (header, "threadframe_adapter.h", "threadprogress_adapter.h", "threadworker_adapter.h",
                 "threadcontext_adapter.h", "threadlifetime_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    for support in ("atomic_progress.h", "progress_atomic_api.h"):
        shutil.copyfile(SIGNAL.parent / support, out / support)
    common = [(FRAME, COMMON, (FRAME,))]
    if local_exports:
        embed_exports(out / "threadframe_adapter.h", native, core / "runtime", "VIVE_THREADFRAME_LOCAL", header, common)
        embed_exports(out / "threadprogress_adapter.h", native, core / "runtime", "VIVE_THREADPROGRESS_LOCAL", header, SCHEDULER)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_threadframe.a", [*common, *SCHEDULER], cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
