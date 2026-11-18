"""Use checked static arrays in the native DCA, On2 AVC and Vorbis consumers."""
from audio_codebooks.build import library
from . import Package

package = Package(
    "audio-codebooks", "audio_codebooks/ffmpeg.patch", "libavcodec/dcadata", (), library,
    ("--enable-decoder=dca,on2avc,vorbis", "--enable-encoder=dca,vorbis"),
    additional_callers=(("libavcodec/on2avcdata", ()), ("libavcodec/vorbis_data", ())),
    caller_conditions=(
        ("libavcodec/dcadata", "CONFIG_DCA_DECODER"), ("libavcodec/dcadata", "CONFIG_DCA_ENCODER"),
        ("libavcodec/on2avcdata", "CONFIG_ON2AVC_DECODER"),
        *(("libavcodec/vorbis_data", "CONFIG_" + flag) for flag in
          ("VORBIS_DECODER", "VORBIS_ENCODER", "OPUS_DECODER", "OPUS_PARSER",
           "LIBOPUS_ENCODER", "LIBOPUS_DECODER", "LIBVORBIS_ENCODER")),
    ),
)
