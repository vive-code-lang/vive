from dsd.build import FIR, DECODE, library
from . import Package

package = Package("dsd", "dsd/ffmpeg.patch", "libavcodec/dsd", FIR, library,
                  ("--enable-decoder=dsd_lsbf,dsd_msbf,dsd_lsbf_planar,dsd_msbf_planar,dst",
                   "--enable-demuxer=dsf,iff", "--enable-encoder=pcm_f32le,pcm_s16le",
                   "--enable-muxer=pcm_f32le,pcm_s16le,framecrc", "--enable-filter=aresample"),
                  additional_callers=(("libavcodec/dsddec",DECODE),))
