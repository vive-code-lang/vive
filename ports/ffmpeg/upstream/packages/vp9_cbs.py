from vp9.cbs.build import ROOTS, library
from . import Package

package = Package("vp9-cbs", "vp9/cbs/ffmpeg.patch", "libavcodec/cbs_vp9", ROOTS, library,
                  ("--enable-decoder=vp9", "--enable-bsf=vp9_metadata,vp9_superframe,vp9_superframe_split,trace_headers",
                   "--enable-demuxer=ivf,matroska"))
