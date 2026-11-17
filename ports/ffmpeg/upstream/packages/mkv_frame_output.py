"""The registered Matroska output packet and side-data publisher."""
from matroska.frame_output.build import ROOTS, library
from . import Package

package = Package("mkv-frame-output", "matroska/frame_output/ffmpeg.patch", "libavformat/matroskadec",
                  ROOTS, library, ("--enable-demuxer=matroska",))
