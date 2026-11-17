from tta.build import CALLERS, library
from . import Package

package = Package("tta", "tta/ffmpeg.patch", "libavcodec/tta", CALLERS["libavcodec/tta"],
                  library, ("--enable-decoder=tta,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le",
                            "--enable-encoder=tta,rawvideo,pcm_u8,pcm_s16le,pcm_s24le,pcm_s32le",
                            "--enable-muxer=tta,matroska,wav,framecrc,crc",
                            "--enable-demuxer=tta,matroska,wav"),
                  additional_callers=tuple((unit, roots) for unit, roots in CALLERS.items()
                                           if unit != "libavcodec/tta"))
