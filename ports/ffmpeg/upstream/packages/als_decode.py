from als.decoder.build import ROOTS, library
from . import Package

package = Package("als-decoder", "als/decoder/ffmpeg.patch", "libavcodec/alsdec", ROOTS, library,
                  ("--enable-decoder=als", "--enable-demuxer=mov", "--enable-protocol=file,pipe",
                   "--enable-encoder=pcm_s16le,pcm_s32le,pcm_f32le", "--enable-muxer=pcm_s16le,pcm_s24le,pcm_s32le,pcm_f32le,crc,framecrc"),
                  configured_roots=(("!CONFIG_LIBVIVE_ALS_TRANSFORM", "als_rice_word"),))
