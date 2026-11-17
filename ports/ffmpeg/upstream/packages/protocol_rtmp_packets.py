from avformat.protocols.rtmp.packets.build import AMF, FRAMING, library
from . import Package


package = Package(feature='rtmp-packets', patch='avformat/protocols/rtmp/packets/ffmpeg.patch',
                  caller='libavformat/rtmppkt', roots=(*FRAMING, *AMF), library=library,
                  native_options=('--enable-network', '--enable-protocol=rtmp'))
