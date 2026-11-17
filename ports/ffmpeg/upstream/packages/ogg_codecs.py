"""Ogg's registered audio, video, Skeleton and OGM stream mappings."""
from ogg.codecs.build import CALLERS, library
from . import Package


package = Package('ogg-codecs', 'ogg/codecs/ffmpeg.patch', *CALLERS[0], library,
                  ('--enable-demuxer=ogg',), additional_callers=CALLERS[1:])
