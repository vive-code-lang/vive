"""Build pooled decoder frames and progress signals."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

ROOTS = {"pool": ("pooled_picture_alloc", "pooled_picture_buffer", "pooled_picture_ref", "pooled_picture_unref",
                  "pooled_picture_replace", "pooled_picture_start", "pooled_picture_finish", "pooled_pictures_open"),
         "signal": ("pooled_progress_step", "pooled_progress_init", "pooled_progress_destroy", "pooled_progress_reset")}
FLAGS = ("--enable-parser=hevc,vp8,vp9", "--enable-decoder=hevc,vp8,vp9,ffv1,png",
         "--enable-demuxer=hevc,ivf,matroska,avi,image_png_pipe", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_progressframe.h"
    shutil.copyfile(HERE / header, out / header)
    for support in ("atomic_progress.h", "progress_atomic_api.h"):
        shutil.copyfile(HERE / support, out / support)
    groups = []
    for module, roots in ROOTS.items():
        source = HERE / (module + ".vive")
        group = (source, roots, (source,))
        adapter = out / ("pooled_" + module + "_adapter.h")
        shutil.copyfile(HERE / adapter.name, adapter)
        if local_exports:
            embed_exports(adapter, native, core / "runtime", "VIVE_POOLED_" + module.upper() + "_LOCAL", header, [group])
        groups.append(group)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_progressframe.a", groups, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, version3=False)
