from h26x.hevc_inter_unit.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-inter-unit", patch="h26x/hevc_inter_unit/ffmpeg.patch",
                  caller="libavcodec/hevc/hevcdec", roots=ROOTS["inter.vive"],
                  library=library, native_options=FLAGS)
