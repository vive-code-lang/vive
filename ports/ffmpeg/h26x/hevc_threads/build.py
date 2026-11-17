"""Build FFmpeg's registered HEVC decoder with Surface context and frame-thread callbacks."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

CALLBACKS = ("hevc_thread_init", "hevc_thread_close", "hevc_thread_flush")
THREADED = ("hevc_thread_update", "hevc_thread_views_equal")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_threads.h"
    for name in (header, "thread_adapter.h", "thread_copy_adapter.h"):
        copyfile(HERE / name, out / name)
    context = HERE / "context.vive"
    groups = [(context, (*CALLBACKS, THREADED[0]), (context,)),
              (runtime.parent / "std/byte_order.vive", (THREADED[1],), ())]
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_threads.a",
                           groups, flags, procedures={THREADED[1]: "byte_equal"})


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
