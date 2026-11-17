"""Build the registered Sorenson Video 1 encoder."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import annexb_build

FLAGS = ("--enable-decoder=svq1,rawvideo", "--enable-encoder=svq1", "--enable-demuxer=mov,rawvideo,nut",
         "--enable-muxer=mov,nut,framecrc,framemd5,rawvideo", "--enable-filter=format,scale")
ROOTS = {"vectors.vive": ("svq1_encode_block",), "plane.vive": ("svq1_plane",),
         "stream.vive": ("svq1_start", "svq1_ident", "svq1_end", "svq1_encode")}


def library(out, core, native, cc, cflags=(), local_exports=False):
    return annexb_build.library(HERE, out, core, native, cc, cflags, local_exports,
                                ROOTS, "svq1_encode.h", "VIVE_SVQ1_ENCODE_LOCAL",
                                extra_headers=(HERE / "svq1_plane_host.h", HERE / "svq1_stream_host.h"))


if __name__ == "__main__":
    a = annexb_build.options(HERE, __doc__)
    annexb_build.registered(a, HERE, FLAGS, library, unit="svq1enc", groups=ROOTS, version3=False)
