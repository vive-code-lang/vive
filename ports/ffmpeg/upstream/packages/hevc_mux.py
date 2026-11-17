from h26x.hevc_mux.build import FLAGS, RECORD, WRITE, library
from h26x.hevc_mux.parameters.build import ROOTS as PARAMETERS
from . import Package

package = Package("hevc-mux", "h26x/hevc_mux/ffmpeg.patch", "libavformat/hevc",
                  (*RECORD, *WRITE, *PARAMETERS), library, FLAGS)
