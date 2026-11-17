from rectangle.build import FLAGS, PROVIDER, ROOTS
from . import Package, external_archive

package = Package("rectangle", "rectangle/ffmpeg.patch", "libavcodec/h264_cabac", ROOTS,
                  external_archive(PROVIDER.build), FLAGS,
                  additional_callers=(("libavcodec/h264_cavlc", ROOTS),
                                      ("libavcodec/rv34", ROOTS), ("libavcodec/svq3", ROOTS)))
