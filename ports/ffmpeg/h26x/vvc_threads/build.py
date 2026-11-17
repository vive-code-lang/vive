"""Build FFmpeg's VVC task graph, stage workers and frame lifecycle."""
from pathlib import Path
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

HERE = Path(__file__).resolve().parent
ROOTS = {"scheduler.vive": ("vvc_thread_signal", "vvc_thread_listen", "vvc_thread_run", "vvc_thread_init",
                            "vvc_thread_free", "vvc_thread_submit", "vvc_thread_wait")}
EXPORTS = {"scheduler.vive": (*ROOTS["scheduler.vive"], "vtg_ready_after", "vvc_thread_complete")}
FLAGS = ("--enable-decoder=vvc", "--enable-parser=vvc", "--enable-demuxer=vvc", "--enable-muxer=framecrc,rawvideo")
LIBRARY = NativeLibrary(HERE, "vive_vvc_threads.h", "vvc_threads_adapter.h", "VIVE_VVC_THREADS_LOCAL",
                        "libvive_vvc_threads.a", tuple((HERE / source, names, (HERE / "scheduler.vive",))
                                                       for source, names in EXPORTS.items()))


def library(out, core, native, cc, cflags=(), local_exports=False):
    return LIBRARY.build(out, core, native, cc, local_exports, flags=cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="vvc/thread", groups=ROOTS, version3=False)
