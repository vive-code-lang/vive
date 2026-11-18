from avdevice.v4l2capture.build import NAMES, library
from . import Package

package = Package(
    feature="v4l2-capture", patch="avdevice/v4l2capture/ffmpeg.patch",
    caller="libavdevice/v4l2", roots=NAMES[1:], library=library,
    caller_conditions=(("libavdevice/v4l2", "CONFIG_V4L2_INDEV"),),
    native_options=("--enable-indev=v4l2",),
)
