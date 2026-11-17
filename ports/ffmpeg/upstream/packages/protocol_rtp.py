from avformat.protocols.rtp.build import CRYPTO, SECURE, TRANSPORT, library
from . import Package


package = Package(
    feature='rtp', patch='avformat/protocols/rtp/ffmpeg.patch', caller='libavformat/rtpproto',
    roots=(*TRANSPORT, 'url_rtp_udp_query'), library=library, native_options=(),
    additional_callers=(('libavformat/srtp', CRYPTO), ('libavformat/srtpproto', SECURE)),
)
