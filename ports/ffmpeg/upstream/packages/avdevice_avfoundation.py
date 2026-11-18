from avdevice.avfoundation.build import NAMES, library
from . import Package

package = Package(feature="avf-packet", patch="avdevice/avfoundation/ffmpeg.patch", caller="libavdevice/avfoundation",
                  roots=NAMES, library=library, caller_conditions=(("libavdevice/avfoundation", "CONFIG_AVFOUNDATION_INDEV"),),
                  native_options=("--enable-avfoundation", "--enable-indev=avfoundation"))
