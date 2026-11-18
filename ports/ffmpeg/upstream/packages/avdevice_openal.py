from avdevice.openal.build import NAMES,library
from . import Package
package=Package(feature="openal-capture",patch="avdevice/openal/ffmpeg.patch",caller="libavdevice/openal-dec",
                roots=NAMES[1:],library=library,caller_conditions=(("libavdevice/openal-dec","CONFIG_OPENAL_INDEV"),),
                native_options=("--enable-openal","--enable-indev=openal"))
