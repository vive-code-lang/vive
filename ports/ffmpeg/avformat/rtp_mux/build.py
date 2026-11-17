"""Build the registered RTP session, packet writer and RTCP sender."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

FLAGS = ("--enable-network", "--enable-demuxer=rtp,sdp,h264,hevc,mov", "--enable-protocol=udp,rtp",
         "--enable-decoder=h264,hevc", "--enable-parser=h264,hevc",
         "--enable-muxer=rtp,h264,hevc,framecrc,framemd5,rawvideo")
ROOTS = ("rtp_mux_header", "rtp_mux_write", "rtp_mux_datagram", "rtp_mux_sender_report", "rtp_mux_trailer")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for p in (HERE / "vive_rtp_mux.h", HERE / "rtp_mux_adapter.h",
              HERE / "session" / "rtp_tx_session_adapter.h"):
        copyfile(p, out / p.name)
    packet, codecs = HERE / "packet.vive", HERE / "codecs.vive"
    header, wire = HERE / "session" / "header.vive", HERE / "session" / "wire.vive"
    return archive_exports(out, native, runtime, cc, "vive_rtp_mux.h", "libvive_rtp_mux.a",
                           [(codecs, ("rtp_mux_supported",), ()), (header, (ROOTS[0],), (header,)),
                            (packet, (ROOTS[1],), (packet,)), (wire, ROOTS[2:], (wire,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
