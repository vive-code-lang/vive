"""Build the RTP demuxer with registered checked packet, time and RTCP handling."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build

QUEUE = ("rtp_demux_receive", "rtp_demux_take", "rtp_demux_queue_time", "rtp_demux_reset")
SESSION = ("rtp_demux_find", "rtp_demux_open", "rtp_demux_crypto", "rtp_demux_close",
           "rtp_demux_fmtp", "rtp_demux_finalize_buffer")
FLAGS = ("--enable-network", "--enable-demuxer=rtp,sdp,h264,hevc,mov", "--enable-protocol=rtp,udp",
         "--enable-parser=h264,hevc", "--enable-decoder=h264,hevc",
         "--enable-muxer=rtp,h264,hevc,framecrc,framemd5,rawvideo")


def library(out, native, cc, runtime, flags=()):
    from avformat.rtp_demux.payload.build import prepare as payload
    from avformat.rtp_demux.rtcp.build import prepare as rtcp
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_rtp_demux.h", "rtp_demux_adapter.h", "rtp_rx_queue.h", "rtp_rx_session.h"):
        copyfile(HERE / name, out / name)
    queue, session = HERE / "queue.vive", HERE / "session.vive"
    return archive_exports(out, native, runtime, cc, "vive_rtp_demux.h", "libvive_rtp_demux.a",
                           [(queue, (*QUEUE, "rtp_demux_distance"), (queue,)),
                            (session, SESSION, (session,)), *rtcp(out), *payload(out)], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)
    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
