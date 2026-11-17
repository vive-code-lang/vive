from rv34_mc.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("rv34-mc", "rv34_mc/ffmpeg.patch", "libavcodec/rv34",
                  ROOTS["motion.vive"], library, FLAGS)
