from fftools.command_package import command_package


package = command_package("sync_queue", "sync_queue", {
    "receive": (
        "ffmpeg_sq_offset",
        "ffmpeg_sq_aligned",
        "ffmpeg_sq_samples",
        "ffmpeg_sq_receive_one",
        "ffmpeg_sq_receive_any",
        "ffmpeg_sq_receive",
    ),
    "send": (
        "ffmpeg_sq_end",
        "ffmpeg_sq_timebase",
        "ffmpeg_sq_send",
        "ffmpeg_sq_alloc",
        "ffmpeg_sq_stream",
        "ffmpeg_sq_limits",
        "ffmpeg_sq_free",
    ),
    "timeline": (
        "ffmpeg_sq_finish",
        "ffmpeg_sq_update_ts",
        "ffmpeg_sq_heartbeat",
    ),
})
