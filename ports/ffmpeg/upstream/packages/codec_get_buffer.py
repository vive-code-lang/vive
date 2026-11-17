"""Default AVCodec decoder buffer allocation for audio, video and hardware frames."""
from avcodec.get_buffer.build import ROOTS, library
from . import Package

package = Package("get-buffer", "avcodec/get_buffer/ffmpeg.patch", "libavcodec/get_buffer", ROOTS, library)
