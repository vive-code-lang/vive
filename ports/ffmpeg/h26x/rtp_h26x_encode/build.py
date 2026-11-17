"""Build the Surface AVC and HEVC RTP packetizer in the registered RTP muxer."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

ROOTS = ("rtp_h26x_packet",)
FLAGS = ("--enable-muxer=rtp,framecrc,framemd5", "--enable-demuxer=h264,hevc,mov",
         "--enable-parser=h264,hevc", "--enable-decoder=h264,hevc")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_h26x_encode.h", "rtp_h26x_encode_adapter.h"):
        copyfile(HERE / name, out / name)
    src = HERE / "packet.vive"
    return archive_exports(out, native, runtime, cc, "vive_rtp_h26x_encode.h", "libvive_rtp_h26x_encode.a",
                           [(src, (*ROOTS, "rtp_h26x_fragment_type"), (src,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
