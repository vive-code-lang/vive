from cbs.primitives.build import ROOTS, library
from . import Package

package = Package(feature="cbs-primitives", patch="cbs/primitives/ffmpeg.patch",
                  caller="libavcodec/cbs", roots=ROOTS, library=library,
                  additional_callers=(("libavformat/cbs", ("cbs_scalar_read",)),),
                  caller_conditions=(("libavformat/cbs", "CONFIG_MOV_MUXER"),),
                  native_options=("--enable-bsf=av1_metadata,vp9_metadata,trace_headers",
                                  "--enable-muxer=mp4"))
