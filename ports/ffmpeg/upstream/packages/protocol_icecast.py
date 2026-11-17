from avformat.protocols.icecast.build import ROOTS, library
from . import Package


package = Package('url-icecast', 'avformat/protocols/icecast/ffmpeg.patch', 'libavformat/icecast',
                  ROOTS, library, ('--enable-network', '--enable-protocol=icecast,http,tcp'))
