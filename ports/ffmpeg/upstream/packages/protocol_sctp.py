from avformat.protocols.sctp.build import ROOTS, library
from . import Package


package = Package('url-sctp', 'avformat/protocols/sctp/ffmpeg.patch', 'libavformat/sctp', ROOTS, library,
                  ('--enable-network', '--enable-protocol=sctp'),
                  caller_conditions=(('libavformat/sctp', 'CONFIG_SCTP_PROTOCOL'),))
