"""Build the checked strided rectangle fill used by video decoders."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from avutil.local_exports import NativeLibrary
from bsf import annexb_build

ROOTS = ("ff_rectangle_fill",)
FLAGS = ("--enable-decoder=h264,rv30,rv40,svq3", "--enable-parser=h264,rv34", "--enable-demuxer=h264,mov,rm",
         "--enable-muxer=framecrc,framemd5,rawvideo", "--enable-zlib")
PROVIDER = NativeLibrary(HERE, "vive_rectangle.h", "rectangle_adapter.h", "VIVE_RECTANGLE_LOCAL",
                         "libvive_rectangle.a", ((HERE / "fill.vive", ROOTS, ()),))

def library(out, core, native, cc, flags=(), local_exports=False):
    return PROVIDER.build(out, core, native, cc, local_exports, flags=flags)


if __name__ == "__main__":
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, library, unit="rv34", groups={"fill.vive": ROOTS},
                            version3=False)
