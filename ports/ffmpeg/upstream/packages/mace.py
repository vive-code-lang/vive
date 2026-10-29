from mace.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="mace", patch="mace/ffmpeg.patch", caller="libavcodec/mace",
                  roots=ROOTS["decode.vive"], library=library, native_options=tuple(FLAGS))
