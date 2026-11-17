from avdevice.timefilter.build import NAMES, library
from . import Package

CALLER = "libavdevice/timefilter"
package = Package(
    feature="device-timefilter", patch="avdevice/timefilter/ffmpeg.patch", caller=CALLER,
    roots=NAMES, library=library,
    caller_conditions=tuple((CALLER, "CONFIG_" + name + "_INDEV") for name in ("ALSA", "JACK", "PULSE", "V4L2")),
    native_options=("--enable-indev=v4l2",),
)
