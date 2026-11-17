from vt_bitstream.build import GROUPS, library
from . import Package, external_archive, roots

CALLER = "libavcodec/videotoolbox"
package = Package("vt-bitstream", "vt_bitstream/ffmpeg.patch", CALLER, roots(GROUPS),
                  external_archive(library), caller_conditions=((CALLER, "CONFIG_VIDEOTOOLBOX"),))
