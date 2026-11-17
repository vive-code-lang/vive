from avdevice.pulse_context.build import NAMES,library
from . import Package

package=Package(feature="pulse-context",patch="avdevice/pulse_context/ffmpeg.patch",caller="libavdevice/pulse_audio_common",
                roots=NAMES,library=library,
                caller_conditions=(("libavdevice/pulse_audio_common","CONFIG_PULSE_INDEV"),("libavdevice/pulse_audio_common","CONFIG_PULSE_OUTDEV")),
                native_options=("--enable-libpulse","--enable-indev=pulse","--enable-outdev=pulse"))
