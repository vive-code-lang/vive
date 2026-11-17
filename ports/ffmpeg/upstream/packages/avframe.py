"""AVFrame allocation, ownership, storage and views on FFmpeg's public ABI."""
from avutil.frame.build import ROOTS, library
from . import Package, roots

package = Package("frame", "avutil/frame/ffmpeg.patch", "libavutil/frame",
                  roots(ROOTS), library, ())
