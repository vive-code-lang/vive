from avformat.protocols.tls_schannel.build import ROOTS, library
from . import Package


package = Package('url-schannel', 'avformat/protocols/tls_schannel/ffmpeg.patch', 'libavformat/tls_schannel',
                  tuple(root for root in ROOTS if root != 'url_schannel_keys'), library,
                  ('--enable-network', '--enable-protocol=tls,dtls,tcp,udp'),
                  configured_roots=(('HAVE_SECPKGCONTEXT_KEYINGMATERIALINFO', 'url_schannel_keys'),),
                  caller_conditions=(('libavformat/tls_schannel', ('CONFIG_SCHANNEL', 'CONFIG_TLS_PROTOCOL')),))
