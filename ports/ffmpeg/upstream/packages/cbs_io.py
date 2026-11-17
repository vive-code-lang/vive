from cbs.instances import format_name
from cbs.io.build import READ_ONLY, ROOTS, library
from . import Package

package = Package(feature="cbs-io", patch="cbs/io/ffmpeg.patch",
                  caller="libavcodec/cbs", roots=ROOTS, library=library,
                  additional_callers=(("libavformat/cbs", tuple(map(format_name, READ_ONLY))),),
                  caller_conditions=(("libavformat/cbs", "CONFIG_MOV_MUXER"),),
                  native_options=("--enable-bsf=av1_metadata,h264_metadata,vp9_metadata", "--enable-muxer=mp4"))
