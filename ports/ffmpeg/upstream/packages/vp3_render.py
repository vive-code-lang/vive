"""VP3, VP4 and Theora reconstruction and ordered slice output."""
from vp3.render.build import ROOTS, library
from . import Package, external_archive

package = Package("vp3-render", "vp3/render/ffmpeg.patch", "libavcodec/vp3", ROOTS,
                  external_archive(library), ("--enable-decoder=vp3,vp4,theora", "--enable-demuxer=avi,ogg,matroska"))
