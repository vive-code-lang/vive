"""The registered FFmpeg adpcmenc.c encoder family."""

ROOTS = {
    "encoders/layout.vive": ("enc_layout", "enc_packet_span"),
    "encoders/extradata.vive": ("enc_ms_extradata",),
    "encoders/lane.vive": ("enc_write_lane",),
}

ENCODERS = dict.fromkeys((
    "ADPCM_IMA_WAV", "ADPCM_IMA_QT", "ADPCM_IMA_AMV", "ADPCM_IMA_APM",
    "ADPCM_IMA_ALP", "ADPCM_IMA_SSI", "ADPCM_IMA_WS", "ADPCM_SWF",
    "ADPCM_MS", "ADPCM_YAMAHA", "ADPCM_ARGO",
), "vive_adpcm_encode_frame")
