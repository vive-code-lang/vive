from eightbps.build import FLAGS, ROOTS, library as build_library
from . import Package

def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)

package = Package(feature='eightbps', patch='eightbps/ffmpeg.patch', caller='libavcodec/8bps',
                  roots=ROOTS['decode.vive'], library=library, native_options=tuple(FLAGS))
