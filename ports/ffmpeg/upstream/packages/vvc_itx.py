from h26x.vvc_itx.build import FLAGS, LINES, PIXELS, library as build_library
from . import Package


def library(link,compiler,cc,runtime):
    return build_library(link,runtime.parent,compiler,cc)


package=Package("vvc-itx","h26x/vvc_itx/ffmpeg.patch","libavcodec/vvc/itx_1d",LINES,library,FLAGS,
                additional_callers=(("libavcodec/vvc/dsp",PIXELS),))
