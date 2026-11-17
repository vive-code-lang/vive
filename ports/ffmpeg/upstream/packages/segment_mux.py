from avformat.adaptive.segment_mux.build import ROOTS, library
from . import Package

package = Package("segment-mux", "avformat/adaptive/segment_mux/ffmpeg.patch",
                  "libavformat/segment", ROOTS, library, ("--enable-muxer=segment,stream_segment",))
