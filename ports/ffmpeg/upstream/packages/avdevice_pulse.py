from avdevice.pulse.build import MODULES,library
from . import Package
package=Package(feature="pulse-pcm",patch="avdevice/pulse/ffmpeg.patch",caller="libavdevice/pulse_audio_dec",
                roots=("pulse_capture_packet",),library=library,additional_callers=(("libavdevice/pulse_audio_enc",MODULES["output"]),),
                caller_conditions=(("libavdevice/pulse_audio_dec","CONFIG_PULSE_INDEV"),("libavdevice/pulse_audio_enc","CONFIG_PULSE_OUTDEV")),
                native_options=("--enable-libpulse","--enable-indev=pulse","--enable-outdev=pulse"))
