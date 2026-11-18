from wmalossless.build import MODULES, library
from . import Package

package = Package("wma-lossless", "wmalossless/ffmpeg.patch", "libavcodec/wmalosslessdec",
                  tuple(root for group in MODULES.values() for root in group), library,
                  ("--enable-decoder=wmalossless", "--enable-demuxer=asf",
                   "--enable-encoder=pcm_s16le,pcm_s24le,pcm_s32le",
                   "--enable-muxer=pcm_s16le,pcm_s24le,pcm_s32le", "--enable-filter=aformat,aresample"),
                  additional_callers=(("libavcodec/wma_common", ("wma_frame_len_bits",)),))
