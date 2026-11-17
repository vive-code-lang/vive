"""Register Ogg page intake, logical streams, packet delivery, duration and seeks."""
from ogg.demux.build import ROOTS, STANDALONE, library
from . import Package


package = Package('ogg-demux', 'ogg/demux/ffmpeg.patch', 'libavformat/oggdec', ROOTS, library,
                  ('--enable-demuxer=ogg',),
                  configured_roots=tuple(('!CONFIG_LIBVIVE_OGGLACING', name) for name in STANDALONE))
