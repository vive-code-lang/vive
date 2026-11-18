from avformat.adaptive.hls_playlist.build import ROOTS, library
from . import Package

package = Package("hls-playlist", "avformat/adaptive/hls_playlist/ffmpeg.patch",
                  "libavformat/hlsplaylist", ROOTS, library, ("--enable-muxer=hls,dash",))
