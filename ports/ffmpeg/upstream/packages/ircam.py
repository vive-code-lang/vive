from ircam.build import INPUT, OUTPUT, library
from . import Package

package = Package(feature="ircam", patch="ircam/ffmpeg.patch", caller="libavformat/ircamdec",
                  roots=INPUT, library=library, additional_callers=(("libavformat/ircamenc", OUTPUT),),
                  native_options=("--enable-demuxer=ircam", "--enable-muxer=ircam"),
                  native_patches=("native-fixes.patch",))
