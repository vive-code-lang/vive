from rectangle.build import FLAGS, PROVIDER, ROOTS
from . import Package, external_archive

package = Package("rectangle", "rectangle/ffmpeg.patch", "libavcodec/h264_cabac", ROOTS,
                  external_archive(PROVIDER.build), FLAGS,
                  additional_callers=(("libavcodec/h264_cavlc", ROOTS),),
                  caller_features=(("libavcodec/rv34", "!CONFIG_LIBVIVE_RV34_MACROBLOCK", ROOTS),
                                   ("libavcodec/rv34", "!CONFIG_LIBVIVE_RV34_VECTORS", ROOTS),
                                   ("libavcodec/svq3", "!CONFIG_LIBVIVE_SVQ3_PREDICTION", ROOTS)))
