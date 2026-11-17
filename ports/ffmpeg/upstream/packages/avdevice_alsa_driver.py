from avdevice.alsa_driver.build import MODULES,library
from . import Package

package=Package(feature="alsa-driver",patch="avdevice/alsa_driver/ffmpeg.patch",caller="libavdevice/alsa",
                roots=(*MODULES["pcm"][1:],*MODULES["list"]),library=library,
                caller_conditions=(("libavdevice/alsa","CONFIG_ALSA_INDEV"),("libavdevice/alsa","CONFIG_ALSA_OUTDEV")),
                native_options=("--enable-alsa","--enable-indev=alsa","--enable-outdev=alsa"))
