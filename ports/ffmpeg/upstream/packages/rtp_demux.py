from avformat.rtp_demux.build import FLAGS, QUEUE, SESSION, library
from avformat.rtp_demux.payload.build import ROOTS as PAYLOAD
from avformat.rtp_demux.rtcp.build import ROOTS as RTCP
from . import Package

package = Package("rtp-demux", "avformat/rtp_demux/ffmpeg.patch", "libavformat/rtpdec",
                  (*QUEUE, *SESSION, *PAYLOAD, *RTCP), library, FLAGS)
