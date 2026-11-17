"""Build the registered HEVC RTP depacketizer and SDP parameter reader."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

PACKET = ("rtp_hevc_receive",)
SDP = ("rtp_hevc_line", "rtp_hevc_attribute")
FLAGS = ("--enable-network", "--enable-demuxer=sdp,rtp,hevc", "--enable-protocol=udp,rtp",
         "--enable-decoder=hevc", "--enable-parser=hevc", "--enable-muxer=hevc,framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_hevc_decode.h", "rtp_hevc_decode_adapter.h"):
        copyfile(HERE / name, out / name)
    wire, sdp = HERE / "packet.vive", HERE / "sdp.vive"
    return archive_exports(out,native,runtime,cc,"vive_rtp_hevc_decode.h","libvive_rtp_hevc_decode.a",
                           [(wire, (*PACKET, "rtp_hevc_header"), (wire,)), (sdp, SDP, (sdp,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
