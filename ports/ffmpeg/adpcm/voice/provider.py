"""Microsoft, Creative, Shockwave Flash and Zork ADPCM decoders."""

ROOTS = {
    "packet.vive": ("voice_packet",),
    "ms.vive": ("voice_ms_plane",),
    "creative.vive": ("voice_ct_plane", "voice_sb_stream"),
    "swf.vive": ("voice_swf_plane",),
    "zork.vive": ("voice_zork_plane",),
}

DECODERS = {name: "vive_voice_frame" for name in (
    "ADPCM_MS", "ADPCM_CT", "ADPCM_SBPRO_2", "ADPCM_SBPRO_3",
    "ADPCM_SBPRO_4", "ADPCM_SWF", "ADPCM_ZORK",
)}
