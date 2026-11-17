from adpcm.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="adpcm", patch="adpcm/ffmpeg.patch", caller="libavcodec/adpcm",
                  roots=ROOTS["yamaha.vive"], library=library, native_options=tuple(FLAGS))
