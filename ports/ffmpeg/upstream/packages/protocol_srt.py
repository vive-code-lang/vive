from avformat.protocols.srt.build import ROOTS, library
from . import Package


package = Package('url-srt', 'avformat/protocols/srt/ffmpeg.patch', 'libavformat/libsrt', ROOTS, library,
                  ('--enable-network', '--enable-protocol=libsrt'),
                  caller_conditions=(('libavformat/libsrt', 'CONFIG_LIBSRT_PROTOCOL'),))
