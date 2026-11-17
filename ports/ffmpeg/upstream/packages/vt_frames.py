"""CoreVideo software format negotiation, frame pools and plane transfers."""
from vt_frames.build import CALLERS, library
from . import Package

CALLER = "libavutil/hwcontext_videotoolbox"
package = Package("vt-frames", "vt_frames/ffmpeg.patch", CALLER, CALLERS, library,
                  caller_conditions=((CALLER, "CONFIG_VIDEOTOOLBOX"),))
