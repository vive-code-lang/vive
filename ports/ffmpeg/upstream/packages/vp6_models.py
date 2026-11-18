from vp6.models.build import DECODER, DIAGONAL, library
from . import Package

package = Package("vp6models", "vp6/models/ffmpeg.patch", "libavcodec/vp6", DECODER,
                  library, ("--enable-decoder=vp6,vp6a,vp6f", "--enable-demuxer=avi,ea,flv,mov"),
                  additional_callers=(("libavcodec/vp6dsp", DIAGONAL),))
