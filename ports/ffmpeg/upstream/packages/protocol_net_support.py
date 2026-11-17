from avformat.protocols.network.support.build import ROOTS, library
from . import Package


package = Package(feature='network-support', patch='avformat/protocols/network/support/ffmpeg.patch',
                  caller='libavformat/network', roots=ROOTS, library=library, native_options=('--enable-network',))
