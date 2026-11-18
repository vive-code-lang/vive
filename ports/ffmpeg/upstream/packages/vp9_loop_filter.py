from vp9.loop_filter.build import ROOTS, library
from . import Package

package = Package("vp9-loop-filter", "vp9/loop_filter/ffmpeg.patch", "libavcodec/vp9lpf", ROOTS[:1], library,
                  ("--enable-decoder=vp9", "--enable-demuxer=ivf,matroska"), additional_callers=(("libavcodec/vp9dsp", ROOTS[1:]),),
                  shared_products=(("vive_vp9_dsp_providers.h", "vp9"),),
                  shared_headers=("vp9_filter_dsp.h",))
