from avdevice.sndio.build import MODULES,library
from . import Package

package=Package(feature="sndio-device",patch="avdevice/sndio/ffmpeg.patch",caller="libavdevice/sndio",
                roots=MODULES["driver"][1:],library=library,
                additional_callers=(("libavdevice/sndio_dec",MODULES["capture"]),("libavdevice/sndio_enc",MODULES["playback"])),
                caller_conditions=(("libavdevice/sndio","CONFIG_SNDIO_INDEV"),("libavdevice/sndio","CONFIG_SNDIO_OUTDEV"),
                                   ("libavdevice/sndio_dec","CONFIG_SNDIO_INDEV"),("libavdevice/sndio_enc","CONFIG_SNDIO_OUTDEV")),
                native_options=("--enable-sndio","--enable-indev=sndio","--enable-outdev=sndio"))
