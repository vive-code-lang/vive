from avdevice.audiotoolbox.build import NAMES, library
from . import Package

package = Package(feature="at-queue", patch="avdevice/audiotoolbox/ffmpeg.patch", caller="libavdevice/audiotoolbox",
                  roots=NAMES[1:], library=library, caller_conditions=(("libavdevice/audiotoolbox", "CONFIG_AUDIOTOOLBOX_OUTDEV"),),
                  native_options=("--enable-audiotoolbox", "--enable-outdev=audiotoolbox"))
