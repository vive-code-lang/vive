from avformat.protocols.prompeg.build import PACKETS, TRANSPORT, library
from . import Package


package = Package(feature='prompeg', patch='avformat/protocols/prompeg/ffmpeg.patch', caller='libavformat/prompeg',
                  roots=(*PACKETS, *TRANSPORT), library=library, native_options=())
