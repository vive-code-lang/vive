"""Registered libavutil floating vectors, reductions and CPU selection."""
from avutil.float_dsp.build import DOT, MAPS, library
from . import Package

package = Package(
    "float_dsp", "avutil/float_dsp/ffmpeg.patch", "libavutil/float_dsp",
    (*MAPS, DOT, "fdsp_select"), library,
    additional_callers=(("libavutil/float_scalarproduct", (DOT,)),),
    configured_roots=(("HAVE_RVV", "dsp_rvv_chunk"),),
)
