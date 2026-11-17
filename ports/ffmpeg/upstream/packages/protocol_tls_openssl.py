from avformat.protocols.tls_openssl.build import ROOTS, library
from . import Package


package = Package('url-openssl', 'avformat/protocols/tls_openssl/ffmpeg.patch', 'libavformat/tls_openssl',
                  ROOTS, library, ('--enable-protocol=tls,dtls',),
                  caller_conditions=(('libavformat/tls_openssl', 'CONFIG_OPENSSL'),))
