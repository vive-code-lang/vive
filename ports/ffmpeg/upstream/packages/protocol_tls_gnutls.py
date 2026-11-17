from avformat.protocols.tls_gnutls.build import ROOTS, library
from . import Package


package = Package('url-gnutls', 'avformat/protocols/tls_gnutls/ffmpeg.patch',
                  'libavformat/tls_gnutls', ROOTS, library,
                  ('--enable-network', '--enable-protocol=tls,dtls,tcp,udp'),
                  caller_conditions=(('libavformat/tls_gnutls', ('CONFIG_GNUTLS','CONFIG_TLS_PROTOCOL')),))
