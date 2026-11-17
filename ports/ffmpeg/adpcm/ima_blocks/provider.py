"""Checked FFmpeg IMA-family block decoders."""
ROOTS = {
    "packet.vive": ("ima_block_packet",),
    "wav.vive": ("ima_wav_lane",),
    "dk3.vive": ("ima_dk3_block",),
    "linear.vive": ("ima_block_lane",),
}

DECODERS = {f"ADPCM_{name}": f"vive_{name.lower()}_block_frame" for name in (
    "IMA_WAV", "IMA_XBOX", "IMA_DK3", "IMA_QT", "IMA_DK4", "IMA_DAT4", "IMA_RAD", "IMA_SMJPEG", "IMA_ISS", "IMA_AMV", "4XM",
)}
