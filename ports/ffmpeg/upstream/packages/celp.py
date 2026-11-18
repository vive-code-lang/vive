"""CELP speech-codec fixed and floating sample filters."""
from celp.build import FIR, FIXED, MIPS, POLE, library
from celp.build import SCHEDULE_PRODUCTS
from . import Package

package = Package("celp", "celp/ffmpeg.patch", "libavcodec/celp_filters", (*FIXED, *FIR, *POLE), library,
                  ("--enable-decoder=amrnb,amrwb,g723_1,g728,g729,qcelp,ra_144,ra_288,sipr,wmavoice,pcm_s16le",
                   "--enable-encoder=pcm_s16le,ra_144,g723_1", "--enable-parser=amr,g723_1,g729,sipr", "--enable-demuxer=amr,g723_1,g728,g729,asf,mov,qcp,rm,wav",
                   "--enable-muxer=pcm_s16le,framecrc,g723_1,rm,wav", "--enable-filter=aresample,aformat,anull"),
                  additional_callers=(("libavcodec/mips/celp_filters_mips", MIPS),),
                  caller_conditions=(("libavcodec/mips/celp_filters_mips",
                                      ("ARCH_MIPS", "HAVE_MIPSFPU", "HAVE_INLINE_ASM",
                                       "!HAVE_MIPS32R6", "!HAVE_MIPS64R6")),),
                  shared_products=SCHEDULE_PRODUCTS, configure_patches=("celp/schedule.patch",))
