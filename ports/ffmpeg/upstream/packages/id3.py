from avformat.id3.build import EXTRAS, HEADER, V1, WRITER, library
from . import Package

package = Package("id3", "avformat/id3/ffmpeg.patch", "libavformat/id3v2",
                  HEADER + EXTRAS, library, ("--enable-demuxer=mp3", "--enable-muxer=mp3"),
                  additional_callers=(("libavformat/id3v1", V1), ("libavformat/id3v2enc", WRITER)),
                  native_patches=("extras/registration.patch", "write/registration.patch"))
