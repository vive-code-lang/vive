from fftools.command_package import command_package


package = command_package("input_packets", "ffmpeg_demux", {
    "packet": (
        "ffmpeg_ip_report_stream",
        "ffmpeg_ip_process",
        "ffmpeg_ip_send",
        "ffmpeg_ip_programs",
        "ffmpeg_ip_thread_init",
        "ffmpeg_ip_thread_release",
    ),
    "readrate": (
        "ffmpeg_ip_readrate",
    ),
    "timestamps": (
        "ffmpeg_ip_loop_seek",
        "ffmpeg_ip_dts",
        "ffmpeg_ip_fix",
    ),
})
