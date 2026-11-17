"""Registered IMA game-stream decoders from libavcodec/adpcm.c."""
ROOTS = {
    "ima_game/packet.vive": ("game_ima_packet", "game_ima_header"),
    "ima_game/stream.vive": ("game_ima_plane",),
    "ima_game/hvqm.vive": ("game_hvqm_packet", "game_hvqm_plane"),
}
DECODERS = {
    "ADPCM_IMA_" + name: "vive_game_" + name.lower() + "_frame"
    for name in (
        "ACORN", "APC", "APM", "CUNNING", "EA_EACS", "EA_SEAD", "ESCAPE",
        "MAGIX", "MOFLEX", "MTF", "OKI", "PDA", "SSI", "ALP", "WS",
    )
}
DECODERS.update(dict.fromkeys(("ADPCM_IMA_HVQM2", "ADPCM_IMA_HVQM4"), "vive_game_hvqm_frame"))
