from mxf.mux.build import LIBRARY, ROOTS
from . import Package, external_archive, roots

package = Package("mxf-mux", "mxf/mux/ffmpeg.patch", "libavformat/mxfenc", roots(ROOTS),
                  external_archive(LIBRARY.build), ("--enable-muxer=mxf,mxf_d10,mxf_opatom", "--enable-demuxer=mxf"))
