from au.build import INPUT, OUTPUT, library
from . import Package


package = Package("au", "au/ffmpeg.patch", "libavformat/au", (), library,
                  ("--enable-demuxer=au", "--enable-muxer=au"),
                  configured_roots=tuple(("CONFIG_AU_DEMUXER", root) for root in INPUT) +
                                   tuple(("CONFIG_AU_MUXER", root) for root in OUTPUT))
