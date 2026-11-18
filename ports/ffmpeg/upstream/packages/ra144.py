from realaudio.ra144.build import DECODER, ENCODER, FLAGS, build
from celp.build import SCHEDULE_PRODUCTS
from . import Package, external_archive

package = Package("ra144", "realaudio/ra144/ffmpeg.patch", "libavcodec/ra144dec", DECODER,
                  external_archive(build), FLAGS, additional_callers=(("libavcodec/ra144enc", ENCODER),),
                  caller_conditions=(("libavcodec/ra144dec", "CONFIG_RA_144_DECODER"),
                                     ("libavcodec/ra144enc", "CONFIG_RA_144_ENCODER")),
                  shared_products=SCHEDULE_PRODUCTS, configure_patches=("celp/schedule.patch",))
