"""MOV/MP4 chunk offsets, sync samples and partial-sync samples."""
from mov.index.build import ROOTS, library
from . import Package

package = Package("mov-index", "mov/index/ffmpeg.patch", "libavformat/mov",
                  ROOTS, library, ("--enable-demuxer=mov",))
