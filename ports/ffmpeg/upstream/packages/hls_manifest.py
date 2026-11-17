from avformat.adaptive.hls_manifest.build import ROOTS, library
from . import Package

package = Package("hls-manifest", "avformat/adaptive/hls_manifest/ffmpeg.patch",
                  "libavformat/hls", ROOTS, library, ("--enable-demuxer=hls",))
