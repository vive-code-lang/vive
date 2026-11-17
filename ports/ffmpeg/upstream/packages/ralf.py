from ralf.build import FLAGS, ROOTS, build
from . import Package, external_archive

package = Package("ralf", "ralf/ffmpeg.patch", "libavcodec/ralf", ROOTS, external_archive(build), FLAGS)
