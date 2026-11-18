from mxf.mux.inspect.build import LIBRARY, ROOTS
from . import Package, external_archive, roots

package = Package("mxf-inspect", "mxf/mux/inspect/ffmpeg.patch", "libavformat/mxfenc",
                  roots(ROOTS), external_archive(LIBRARY.build),
                  ("--enable-muxer=mxf,mxf_d10,mxf_opatom", "--enable-demuxer=mxf"))
