from avdevice.avfoundation_input.build import library
from . import Package

package = Package(feature="avf-input", patch="avdevice/avfoundation_input/ffmpeg.patch", caller="libavdevice/avfoundation",
                  roots=("avfi_header",), library=library, caller_conditions=(("libavdevice/avfoundation", "CONFIG_AVFOUNDATION_INDEV"),),
                  native_options=("--enable-avfoundation", "--enable-indev=avfoundation"))
