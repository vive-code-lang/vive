"""Build the shared FFmpeg task executor and VVC's FIFO priority buckets."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

PUBLIC = ("avexec_alloc", "avexec_execute", "avexec_free")
WORKER = "avexec_worker"
BUCKETS = ("avexec_bucket_push", "avexec_bucket_take")
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc",
         "--enable-muxer=framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_executor.h", "vive_executor_buckets.h", "vive_codec_task_queue.h",
                 "executor_adapter.h", "vvc_executor_adapter.h"):
        shutil.copyfile(HERE / name, out / name)
    groups = []
    for file, names, adapter, header, macro in (
        ("tasks.vive", (*PUBLIC, WORKER), "executor_adapter.h", "vive_executor.h", "VIVE_AVEXEC_LOCAL"),
        ("buckets.vive", BUCKETS, "vvc_executor_adapter.h", "vive_executor_buckets.h", "VIVE_CODEC_EXEC_LOCAL"),
    ):
        source = HERE / file
        group = (source, names, (source,))
        groups.append(group)
        if local_exports:
            embed_exports(out / adapter, native, core / "runtime", macro, header, [group])
    return archive_exports(out, native, core / "runtime", cc, "vive_executor.h", "libvive_executor.a", groups, cflags)


if __name__ == "__main__":
    a = annexb_build.options(HERE, __doc__)
    annexb_build.registered(a, HERE, FLAGS, library, version3=False)
