from avformat.protocols.rist.build import ROOTS, library
from . import Package


package = Package('url-rist', 'avformat/protocols/rist/ffmpeg.patch', 'libavformat/librist', ROOTS, library,
                  ('--enable-network', '--enable-protocol=librist'),
                  caller_conditions=(('libavformat/librist', 'CONFIG_LIBRIST_PROTOCOL'),))
