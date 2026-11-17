from h26x.hevc_inter_mc.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-inter-mc", patch="h26x/hevc_inter_mc/ffmpeg.patch",
                  caller="libavcodec/hevc/hevcdec", roots=tuple(name for names in ROOTS.values() for name in names),
                  library=library, native_options=FLAGS)
