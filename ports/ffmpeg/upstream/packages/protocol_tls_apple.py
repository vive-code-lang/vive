from avformat.protocols.tls_apple.build import ROOTS, library
from . import Package


package = Package('url-apple-tls', 'avformat/protocols/tls_apple/ffmpeg.patch',
                  'libavformat/tls_securetransport', ROOTS, library,
                  ('--enable-network', '--enable-protocol=tls,tcp'),
                  caller_conditions=(('libavformat/tls_securetransport', ('CONFIG_SECURETRANSPORT', 'CONFIG_TLS_PROTOCOL')),))
