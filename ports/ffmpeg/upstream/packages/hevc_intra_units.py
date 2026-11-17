from h26x.hevc_intra_units.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-intra-units", patch="h26x/hevc_intra_units/ffmpeg.patch",
                  caller="libavcodec/hevc/hevcdec", roots=tuple(name for names in ROOTS.values() for name in names),
                  library=library, native_options=FLAGS)
