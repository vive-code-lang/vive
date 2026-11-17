from avdevice.alsa.build import MODULES,library
from . import Package
package=Package(feature="alsa-pcm",patch="avdevice/alsa/ffmpeg.patch",caller="libavdevice/alsa_dec",
                roots=MODULES["capture"][1:],library=library,additional_callers=(("libavdevice/alsa_enc",MODULES["playback"]),),
                caller_conditions=(("libavdevice/alsa_dec","CONFIG_ALSA_INDEV"),("libavdevice/alsa_enc","CONFIG_ALSA_OUTDEV")),
                native_options=("--enable-alsa","--enable-indev=alsa","--enable-outdev=alsa"))
