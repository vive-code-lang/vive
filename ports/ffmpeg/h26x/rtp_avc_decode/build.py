"""Build the AVC RTP receiver and the packet assembly shared with HEVC."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

WIRE = ("rtp_avc_aggregate", "rtp_avc_copy_aggregate", "rtp_avc_fragment", "rtp_avc_copy_fragment",
        "rtp_avc_receive")
FLAGS = ("--enable-network", "--enable-demuxer=sdp,rtp,h264,hevc", "--enable-protocol=udp,rtp",
         "--enable-decoder=h264,hevc", "--enable-parser=h264,hevc",
         "--enable-muxer=h264,hevc,framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    from h26x.rtp_avc_decode.sdp.build import prepare
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_avc_decode.h", "rtp_avc_decode_adapter.h"):
        copyfile(HERE / name, out / name)
    wire = HERE / "packet.vive"
    return archive_exports(out, native, runtime, cc, "vive_rtp_avc_decode.h", "libvive_rtp_avc_decode.a",
                           [(wire, (*WIRE, "rtp_avc_type"), (wire,)), *prepare(out)], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
