from h26x.hevc_intra.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-intra", patch="h26x/hevc_intra/ffmpeg.patch",
                  caller="libavcodec/hevc/pred", roots=tuple(n for names in ROOTS.values() for n in names),
                  library=library, native_options=FLAGS)
