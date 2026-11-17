"""Registered Sanyo voice recorder ADPCM decoder from libavcodec/adpcm.c."""
ROOTS = {"sanyo/sanyo.vive": ("sanyo_packet", "sanyo_plane")}
DECODERS = {"ADPCM_SANYO": "vive_sanyo_frame"}
