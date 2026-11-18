"""VP3, VP4 and Theora token traversal, run expansion and spatial prediction."""
from vp3.tokens.build import PARSER, ROOTS, library
from . import Package, external_archive

package = Package("vp3-tokens", "vp3/tokens/ffmpeg.patch", "libavcodec/vp3", ROOTS,
                  external_archive(library), ("--enable-decoder=vp3,vp4,theora", "--enable-demuxer=avi,ogg,matroska",
                                               "--enable-parser=vp3"),
                  additional_callers=(("libavcodec/vp3_parser", PARSER),))
