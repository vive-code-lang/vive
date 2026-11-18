from jpeg2000.decoder.build import MCT, ROOTS, library
from . import Package

package = Package("j2k-decoder", "jpeg2000/decoder/ffmpeg.patch",
                  "libavcodec/jpeg2000dec", ROOTS, library, ("--enable-decoder=jpeg2000",),
                  additional_callers=(("libavcodec/jpeg2000dsp", MCT),))
