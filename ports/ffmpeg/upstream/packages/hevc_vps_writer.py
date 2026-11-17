from h26x.hevc_vps_writer.build import FLAGS, ROOTS, library
from . import Package


CALLER = "libavcodec/hevc/ps_enc"
package = Package("hevc-vps-writer", "h26x/hevc_vps_writer/ffmpeg.patch", CALLER, ROOTS,
                  library, FLAGS, caller_conditions=((CALLER, "CONFIG_HEVC_QSV_ENCODER"),))
