"""FFmpeg's built-in Vorbis I encoder, decoder and packet duration parser."""
from vorbis.build import CALLERS, library
from vorbis.check import focused, replay
from . import Package

decoder = "CONFIG_VORBIS_DECODER"
encoder = "CONFIG_VORBIS_ENCODER"
package = Package(
    "vorbis", "vorbis/ffmpeg.patch", *CALLERS[0], library,
    ("--enable-decoder=vorbis", "--enable-encoder=vorbis", "--enable-parser=vorbis",
     "--enable-demuxer=ogg", "--enable-muxer=ogg"),
    focused=focused, replay=replay,
    additional_callers=CALLERS[1:],
    caller_conditions=(("libavcodec/vorbis", decoder), ("libavcodec/vorbis", encoder),
                       ("libavcodec/vorbisdsp", decoder), ("libavcodec/vorbisdec", decoder),
                       ("libavcodec/vorbisenc", encoder)),
)
