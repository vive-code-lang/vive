"""Checked VP3, VP4, Theora and VP56 software reconstruction."""
from vp3.dsp.build import ROOTS, library
from . import Package, external_archive

package = Package("vp3-dsp", "vp3/dsp/ffmpeg.patch", "libavcodec/vp3dsp", ROOTS,
                  external_archive(library), ("--enable-decoder=vp3,vp4,theora", "--enable-demuxer=avi,ogg,matroska"))
