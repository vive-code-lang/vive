from avformat.protocols.tls_mbedtls.build import ROOTS, library
from . import Package


package = Package('url-mbedtls', 'avformat/protocols/tls_mbedtls/ffmpeg.patch',
                  'libavformat/tls_mbedtls', ROOTS, library, ('--enable-protocol=tls,dtls',),
                  caller_conditions=(('libavformat/tls_mbedtls', 'CONFIG_MBEDTLS'),))
