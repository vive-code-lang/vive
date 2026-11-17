from fftools.command_package import command_package


package = command_package("encode", "ffmpeg_enc", {
    "open": (
        "ffmpeg_enc_alloc",
        "ffmpeg_enc_free",
        "ffmpeg_enc_hardware",
        "ffmpeg_enc_open",
    ),
    "packets": (
        "ffmpeg_enc_packets",
    ),
    "stats": (
        "ffmpeg_enc_stat_write",
        "ffmpeg_enc_stat_video",
    ),
    "subtitle": (
        "ffmpeg_enc_subtitle",
    ),
    "worker": (
        "ffmpeg_enc_thread_init",
        "ffmpeg_enc_worker",
        "ffmpeg_enc_recording",
        "ffmpeg_enc_force_key",
        "ffmpeg_enc_frame",
    ),
})
