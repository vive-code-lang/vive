"""Common VideoToolbox codec sessions across FFmpeg's registered video decoders."""
from vt_session.build import ROOTS, library
from . import Package

CALLER = "libavcodec/videotoolbox"
package = Package("vt-session", "vt_session/ffmpeg.patch", CALLER, ROOTS, library,
                  caller_conditions=((CALLER, "CONFIG_VIDEOTOOLBOX"),))
