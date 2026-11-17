"""Register FFmpeg's directly called inverse DCT entry points."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build

ROOTS = {"simple": ("idct_simple",), "compact": ("idct_compact",)}
FLAGS = ("--enable-encoder=dvvideo,mpeg2video,mpeg4,wmv2", "--enable-decoder=dvvideo,mpeg2video,mpeg4,wmv2,wmv3,vc1,rawvideo",
         "--enable-parser=mpegvideo,mpeg4video,vc1", "--enable-demuxer=dv,avi,asf,mov,vc1,vc1t,rawvideo,mpegvideo,m4v",
         "--enable-muxer=dv,avi,asf,mpeg2video,framecrc,rawvideo", "--enable-bsf=extract_extradata")


def library(out, core, native, cc, cflags=(), local_exports=False):
    out.mkdir(exist_ok=True, parents=True)
    header, adapter = "simple_idct_vive.h", "simple_idct_adapter.h"
    for name in (header, adapter):
        copyfile(HERE / name, out / name)
    groups = [(HERE.parent / "idctdsp/simple.vive", ROOTS["simple"], ()),
              (HERE / "compact.vive", ROOTS["compact"], ())]
    if local_exports:
        embed_exports(out / adapter, native, core / "runtime", "VIVE_SIMPLE_IDCT_LOCAL", header, groups)
    return archive_exports(out, native, core / "runtime", cc, header, "libvive_simple_idct.a", groups, cflags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="simple_idct", groups=ROOTS, version3=False)
