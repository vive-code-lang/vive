"""Build FFmpeg's codec thread selection, slice dispatch, and serial execution."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

ROOTS = {"serial": ("codec_serial_jobs",),
         "admission": ("codec_threads_start", "codec_threads_release", "codec_threads_objects"),
         "slice": ("codec_slice_init", "codec_slice_execute", "codec_slice_job", "codec_slice_free")}
FLAGS = ("--enable-parser=h264,mpegvideo", "--enable-decoder=h264,mpeg2video,rawvideo",
         "--enable-demuxer=h264,mpegvideo,rawvideo", "--enable-filter=hflip,transpose",
         "--enable-muxer=framecrc,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_codec_threads.h"
    shutil.copyfile(HERE / header, out / header)
    groups = []
    for module, roots in ROOTS.items():
        source = HERE / (module + ".vive")
        group = (source, roots, (source,))
        adapter = out / ("codec_" + module + "_adapter.h")
        shutil.copyfile(HERE / adapter.name, adapter)
        if local_exports:
            embed_exports(adapter, native, core / "runtime", "VIVE_CODEC_" + module.upper() + "_LOCAL", header, [group])
        groups.append(group)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_codec_threads.a", groups, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, feature="codec-threads", version3=False)
