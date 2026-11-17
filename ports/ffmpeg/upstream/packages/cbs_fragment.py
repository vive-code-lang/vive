from cbs.fragment.build import ROOTS, library
from cbs.instances import format_name
from . import Package

package = Package(feature="cbs-fragment", patch="cbs/fragment/ffmpeg.patch",
                  caller="libavcodec/cbs", roots=ROOTS, library=library,
                  additional_callers=(("libavformat/cbs", tuple(map(format_name, ROOTS))),),
                  caller_conditions=(("libavformat/cbs", "CONFIG_MOV_MUXER"),),
                  native_options=("--enable-bsf=h264_metadata,av1_metadata", "--enable-muxer=mp4"))
