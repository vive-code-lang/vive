from audio_codebooks.coding.build import UNITS, library
from . import Package

callers = tuple(("libavcodec/" + caller, ()) for caller, _ in UNITS.values())
package = Package(
    "audio-coding-tables", "audio_codebooks/coding/ffmpeg.patch", *callers[0], library,
    ("--enable-decoder=dca,vorbis,wmav1,wmav2,wmavoice,wmapro,atrac1,atrac3,atrac3p,amrnb,amrwb,evrc,cook",
     "--enable-encoder=dca,vorbis,wmav1,wmav2"),
    additional_callers=callers[1:],
    caller_conditions=tuple(("libavcodec/" + caller, "CONFIG_" + flag)
                            for caller, flags in UNITS.values() for flag in flags),
)
