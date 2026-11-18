"""The inverse-DCT callback table shared by JPEG and MPEG decoders."""
from idctdsp.build import ROOTS, library
from . import Package

package = Package("idctdsp", "idctdsp/ffmpeg.patch", "libavcodec/idctdsp", ROOTS, library,
                  ("--enable-decoder=mjpeg,mpeg1video,mpeg2video,mpeg4",))
