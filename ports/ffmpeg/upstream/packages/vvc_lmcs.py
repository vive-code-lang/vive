from h26x.vvc_lmcs.build import FLAGS, library as build_library
from . import Package


def library(link,compiler,cc,runtime):
    return build_library(link,runtime.parent,compiler,cc)


package=Package("vvc-lmcs","h26x/vvc_lmcs/ffmpeg.patch","libavcodec/vvc/ps",("vvc_lmcs_tables",),library,FLAGS,
                additional_callers=(("libavcodec/vvc/dsp",("vvc_lmcs_luma","vvc_lmcs_chroma")),
                                    ("libavcodec/vvc/filter",("vvc_lmcs_filter_ctu",))))
