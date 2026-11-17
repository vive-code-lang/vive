from cbs.content.build import ROOTS, FORMAT_ROOTS, library
from . import Package

package = Package(feature="cbs-content", patch="cbs/content/ffmpeg.patch",
                  caller="libavcodec/cbs", roots=ROOTS, library=library,
                  additional_callers=(("libavformat/cbs", FORMAT_ROOTS),),
                  caller_conditions=(("libavformat/cbs", "CONFIG_MOV_MUXER"),),
                  native_options=("--enable-bsf=h264_metadata,av1_metadata", "--enable-muxer=mp4"))
