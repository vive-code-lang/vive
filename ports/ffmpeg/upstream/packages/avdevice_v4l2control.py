from avdevice.v4l2control.build import MODULES, library
from . import Package

package = Package(feature="v4l2-control", patch="avdevice/v4l2control/ffmpeg.patch", caller="libavdevice/v4l2",
                  roots=(*MODULES["device"], *MODULES["header"]), library=library,
                  caller_conditions=(("libavdevice/v4l2", "CONFIG_V4L2_INDEV"),), native_options=("--enable-indev=v4l2",))
