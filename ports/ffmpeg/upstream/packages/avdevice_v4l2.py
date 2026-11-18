from avdevice.v4l2.build import MODULES, library
from . import Package

package = Package(
    feature="v4l2-device", patch="avdevice/v4l2/ffmpeg.patch", caller="libavdevice/v4l2-common",
    roots=("v4l2_lookup",), library=library,
    additional_callers=(("libavdevice/v4l2enc", MODULES["output"]),),
    caller_conditions=(("libavdevice/v4l2-common", "CONFIG_V4L2_INDEV"), ("libavdevice/v4l2-common", "CONFIG_V4L2_OUTDEV"),
                       ("libavdevice/v4l2enc", "CONFIG_V4L2_OUTDEV")),
    native_options=("--enable-indev=v4l2", "--enable-outdev=v4l2"),
)
