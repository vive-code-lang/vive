from avformat.protocols.ftp.build import ROOTS, library
from . import Package

package = Package('url-ftp', 'avformat/protocols/ftp/ffmpeg.patch', 'libavformat/ftp',
                  ROOTS, library, ('--enable-network', '--enable-protocol=ftp,tcp'))
