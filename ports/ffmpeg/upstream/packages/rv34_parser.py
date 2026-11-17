from rv34_parser.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package("rv34-parser", "rv34_parser/ffmpeg.patch", "libavcodec/rv34_parser",
                  ROOTS["picture.vive"], library, FLAGS)
