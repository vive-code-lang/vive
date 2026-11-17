from mxf.mux.descriptors.build import LIBRARY, ROOTS
from . import Package, external_archive

package = Package("mxf-descriptors", "mxf/mux/descriptors/ffmpeg.patch", "libavformat/mxfenc", ROOTS,
                  external_archive(LIBRARY.build), ("--enable-muxer=mxf,mxf_d10,mxf_opatom",))
