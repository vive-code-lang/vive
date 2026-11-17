from twinvq.codebooks.build import library
from . import Package

package = Package(
    "twinvq-codebooks", "twinvq/codebooks/ffmpeg.patch", "libavcodec/twinvq", (), library,
    ("--enable-decoder=metasound,twinvq,ralf",),
    additional_callers=(("libavcodec/metasound", ()), ("libavcodec/twinvqdec", ()), ("libavcodec/ralf", ())),
    caller_conditions=(("libavcodec/twinvq", "CONFIG_METASOUND_DECODER"),
                       ("libavcodec/twinvq", "CONFIG_TWINVQ_DECODER"),
                       ("libavcodec/metasound", "CONFIG_METASOUND_DECODER"),
                       ("libavcodec/twinvqdec", "CONFIG_TWINVQ_DECODER"),
                       ("libavcodec/ralf", "CONFIG_RALF_DECODER")),
)
