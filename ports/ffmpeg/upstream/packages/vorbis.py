"""FFmpeg's built-in Vorbis I encoder, decoder and packet duration parser."""
from vorbis.build import (COMMON, PARSER, SPECTRUM, ENCODE, dec_setup, dec_packet,
                          dec_floor, dec_residue, enc_setup, enc_packet, library)
from . import Package


def entries(*components):
    return tuple(root for c in components for _, names, _ in c.GROUPS for root in names)


decoder = "CONFIG_VORBIS_DECODER"
encoder = "CONFIG_VORBIS_ENCODER"
package = Package(
    "vorbis", "vorbis/ffmpeg.patch", "libavcodec/vorbis_parser", PARSER, library,
    ("--enable-decoder=vorbis", "--enable-encoder=vorbis", "--enable-parser=vorbis",
     "--enable-demuxer=ogg", "--enable-muxer=ogg"),
    additional_callers=(
        ("libavcodec/vorbis", COMMON),
        ("libavcodec/vorbisdsp", ("vorbis_couple",)),
        ("libavcodec/vorbisdec", (*entries(dec_setup, dec_floor, dec_residue, dec_packet),
                                  "vorbis_accumulate")),
        ("libavcodec/vorbisenc", (*entries(enc_setup, enc_packet), *SPECTRUM, *ENCODE, "vorbis_floor_pack")),
    ),
    caller_conditions=(("libavcodec/vorbis", decoder), ("libavcodec/vorbis", encoder),
                       ("libavcodec/vorbisdsp", decoder), ("libavcodec/vorbisdec", decoder),
                       ("libavcodec/vorbisenc", encoder)),
)
