from bsf.cbs_units.build import PPS, TRACE, UNITS, library
from . import Package

package = Package(feature="cbs-units", patch="bsf/cbs_units/ffmpeg.patch",
                  caller="libavcodec/bsf/filter_units", roots=UNITS, library=library,
                  additional_callers=(("libavcodec/bsf/trace_headers", TRACE),
                                      ("libavcodec/bsf/h264_redundant_pps", PPS)),
                  native_options=("--enable-bsf=filter_units,trace_headers,h264_redundant_pps",))
