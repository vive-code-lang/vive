from pcm.format.build import AIFF, PCM, library
from . import Package

package = Package(feature="pcm-format", patch="pcm/format/ffmpeg.patch", caller="libavformat/pcm",
                  roots=PCM, library=library, additional_callers=(("libavformat/aiffdec", AIFF),),
                  native_options=("--enable-demuxer=aiff,pcm_s16le", "--enable-muxer=aiff,pcm_s16le",
                                  "--enable-decoder=pcm_s16le,pcm_s16be", "--enable-encoder=pcm_s16le,pcm_s16be"))
