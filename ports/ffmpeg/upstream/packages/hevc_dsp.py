from h26x.hevc_dsp.build import FLAGS, ROOTS, library as build_library
from . import Package


def library(link, compiler, cc, runtime):
    return build_library(link, runtime.parent, compiler, cc)


package = Package(feature="hevc-dsp", patch="h26x/hevc_dsp/ffmpeg.patch",
                  caller="libavcodec/hevc/dsp", roots=tuple(root for group in ROOTS.values() for root in group),
                  shared_headers=("hevc_filter.h", "sao_callbacks.h"),
                  library=library, native_options=FLAGS)
