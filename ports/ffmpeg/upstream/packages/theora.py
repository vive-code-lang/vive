"""Theora identification, setup tables and decoder extradata in libavcodec."""
from vp3.theora.build import ROOTS, library
from . import Package, external_archive

package = Package("theora", "vp3/theora/ffmpeg.patch", "libavcodec/vp3",
                  ROOTS, external_archive(library),
                  ("--enable-decoder=theora,vp3", "--enable-demuxer=ogg,matroska,avi"))
