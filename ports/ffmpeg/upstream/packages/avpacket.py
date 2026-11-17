"""Public AVPacket, its side data, packet queues and FFmpeg demux/codec boundary."""
from avcodec.packet.build import ROOTS, library
from . import Package, roots

package = Package("avpacket", "avcodec/packet/ffmpeg.patch", "libavcodec/packet", roots(ROOTS), library)
