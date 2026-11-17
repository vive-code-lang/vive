from h26x.hevc_residual.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-residual", patch="h26x/hevc_residual/ffmpeg.patch",
                  caller="libavcodec/hevc/cabac", roots=tuple(name for names in ROOTS.values() for name in names),
                  library=library, native_options=FLAGS)
