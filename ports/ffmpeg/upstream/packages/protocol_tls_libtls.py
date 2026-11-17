from avformat.protocols.tls_libtls.build import ROOTS, library
from . import Package


package = Package('url-libtls', 'avformat/protocols/tls_libtls/ffmpeg.patch', 'libavformat/tls_libtls',
                  ROOTS, library, ('--enable-protocol=tls',),
                  caller_conditions=(('libavformat/tls_libtls', 'CONFIG_LIBTLS'),))
