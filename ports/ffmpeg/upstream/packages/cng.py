"""RFC 3389 comfort-noise packet encoding and audio synthesis."""
from cng.build import DECODER, ENCODER, library
from celp.build import SCHEDULE_PRODUCTS
from . import Package

package = Package("cng", "cng/ffmpeg.patch", "libavcodec/cngenc", ENCODER, library,
                  ("--enable-encoder=comfortnoise,pcm_s16le", "--enable-decoder=comfortnoise,pcm_s16le",
                   "--enable-demuxer=nut,pcm_s16le", "--enable-muxer=nut,pcm_s16le,framecrc",
                   "--enable-filter=aresample,aformat,anull"),
                  additional_callers=(("libavcodec/cngdec", DECODER),),
                  caller_conditions=(("libavcodec/cngenc", "CONFIG_COMFORTNOISE_ENCODER"),
                                     ("libavcodec/cngdec", "CONFIG_COMFORTNOISE_DECODER")),
                  shared_products=SCHEDULE_PRODUCTS, configure_patches=("celp/schedule.patch",))
