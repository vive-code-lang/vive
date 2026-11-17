from fftools.command_package import command_package


package = command_package("decode", "ffmpeg_dec", {
    "setup": (
        "ffmpeg_dec_release",
        "ffmpeg_dec_alloc",
        "ffmpeg_dec_open",
        "ffmpeg_dec_init",
        "ffmpeg_dec_create",
        "ffmpeg_dec_filter",
    ),
    "subtitles": (
        "ffmpeg_dec_subtitle_copy",
        "ffmpeg_dec_subtitle_release",
        "ffmpeg_dec_subtitle_wrap",
        "ffmpeg_dec_subtitle_process",
        "ffmpeg_dec_subtitle_fix",
        "ffmpeg_dec_subtitle_decode",
    ),
    "timestamps": (
        "ffmpeg_dec_sample_rate",
        "ffmpeg_dec_audio_pts",
        "ffmpeg_dec_duration",
        "ffmpeg_dec_transfer",
        "ffmpeg_dec_video",
    ),
    "views": (
        "ffmpeg_dec_view_request",
        "ffmpeg_dec_view_manual",
        "ffmpeg_dec_view_setup",
        "ffmpeg_dec_view_format",
        "ffmpeg_dec_view_buffer",
        "ffmpeg_dec_view_match",
        "ffmpeg_dec_view_device",
    ),
    "worker": (
        "ffmpeg_dec_packet",
        "ffmpeg_dec_thread_init",
        "ffmpeg_dec_thread_uninit",
        "ffmpeg_dec_thread_name",
        "ffmpeg_dec_standalone",
        "ffmpeg_dec_run",
    ),
})
