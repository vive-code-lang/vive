from videodsp.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("videodsp", "videodsp/ffmpeg.patch", "libavcodec/videodsp",
                  ROOTS["edge.vive"], library, FLAGS)
