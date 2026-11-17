from adpcm.adx.build import DEC, ENC, FLAGS, library
from . import Package

package = Package(feature="adx", patch="adpcm/adx/ffmpeg.patch", caller="libavcodec/adx",
                  roots=("adx_coefficients",), library=library, native_options=tuple(FLAGS),
                  additional_callers=(("libavcodec/adxdec", DEC), ("libavcodec/adxenc", ENC),
                                      ("libavcodec/adx_parser", ("adx_parse",))))
