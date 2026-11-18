"""Build the VC-3 encoder's block extraction and component routing."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

ROOTS = {"layout.vive": ("dnxhd_component", "dnxhd_mirror", "dnxhd_load_blocks")}
FLAGS = ("--enable-encoder=dnxhd", "--enable-decoder=rawvideo,dnxhd", "--enable-parser=dnxhd",
         "--enable-muxer=dnxhd,mov,rawvideo,framecrc", "--enable-demuxer=dnxhd,mov,rawvideo")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header, adapter = "dnxhd_blocks_vive.h", "dnxhd_blocks_adapter.h"
    for name in (header, adapter):
        copyfile(HERE / name, out / name)
    copyfile(HERE.parents[1] / "avutil/plane_span.h", out / "dnxhd_blocks_plane.h")
    source = HERE / "layout.vive"
    groups = [(source, ROOTS[source.name], (source,))]
    if local_exports:
        embed_exports(out / adapter, native, core / "runtime", "VIVE_DNXHD_BLOCKS_LOCAL", header, groups)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_dnxhd_blocks.a", groups, cflags)


if __name__ == "__main__":
    a = annexb_build.options(HERE, __doc__)
    annexb_build.registered(a, HERE, FLAGS, library, unit="dnxhdenc", groups=ROOTS,
                            version3=False, feature="dnxhd-blocks")
