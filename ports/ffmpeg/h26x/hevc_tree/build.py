"""Build the registered HEVC transform-tree provider."""
from pathlib import Path
import sys
from shutil import copyfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

GROUPS = {"tree.vive": ("hevc_transform_tree",), "grid.vive": ("hevc_transform_mark",)}
ROOTS = tuple(n for names in GROUPS.values() for n in names)
FLAGS = ("--enable-decoder=hevc", "--enable-demuxer=hevc,mov,matroska,mpegts",
         "--enable-parser=hevc", "--enable-muxer=framecrc,framemd5,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(parents=True, exist_ok=True)
    header = "hevc_transform_tree.h"
    adapter = out / "hevc_transform_tree_adapter.h"
    copyfile(HERE / header, out / header)
    copyfile(HERE / adapter.name, adapter)
    groups = [(HERE / file, names, (HERE / file,) if file == "tree.vive" else ())
              for file, names in GROUPS.items()]
    if local_exports:
        embed_exports(adapter, native, core / "runtime", "VIVE_HEVC_TRANSFORM_TREE_LOCAL", header, groups)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_hevc_tree.a", groups, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="hevc/hevcdec", groups=GROUPS, version3=False)
