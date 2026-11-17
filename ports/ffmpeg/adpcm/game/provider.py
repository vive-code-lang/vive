"""Registered Argonaut Games, AmuseGraphics Movie and Circus ADPCM decoders."""
ROOTS = {"game/decode.vive": ("game_audio_packet", "game_audio_plane")}
DECODERS = dict.fromkeys(("ADPCM_ARGO", "ADPCM_AGM", "ADPCM_CIRCUS"), "vive_game_audio_frame")
