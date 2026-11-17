"""AVCodecParameters lifetime and projection onto the public AVCodecContext ABI."""
from avcodec.parameters.build import ROOTS, library
from . import Package

package = Package("codecpar", "avcodec/parameters/ffmpeg.patch", "libavcodec/codec_par", ROOTS, library)
