"""Shared RealMedia-style SIPR packet reordering for RM, IVR and Matroska."""
from realmedia.sipr.build import ROOTS, library
from . import Package

package = Package("rm-sipr", "realmedia/sipr/ffmpeg.patch", "libavformat/rmsipr",
                  ROOTS, library, ("--enable-demuxer=matroska,rm,ivr",))
