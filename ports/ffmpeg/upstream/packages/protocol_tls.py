from avformat.protocols.tls.build import ROOTS, library
from . import Package


package = Package('url-tls', 'avformat/protocols/tls/ffmpeg.patch', 'libavformat/tls', ROOTS, library,
                  ('--enable-network', '--enable-protocol=tls,dtls,tcp,udp,httpproxy'),
                  caller_conditions=(('libavformat/tls', 'CONFIG_TLS_PROTOCOL'),))
