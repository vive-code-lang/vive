from h26x.vvc_mux.build import FLAGS, RECORD, library
from h26x.vvc_mux.parameters.build import ROOTS as PARAMETERS
from h26x.vvc_mux.writer.build import ROOTS as WRITER
from . import Package

package = Package("vvc-mux", "h26x/vvc_mux/ffmpeg.patch", "libavformat/vvc",
                  (*RECORD, *PARAMETERS, *WRITER), library, FLAGS)
