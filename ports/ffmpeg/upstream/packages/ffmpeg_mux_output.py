"""Checked packet writes, stream lifetimes and reports for the ffmpeg muxer."""
from fftools.command_package import command_package

package = command_package("mux_output", "ffmpeg_mux", {
    "packet": (
        "ffmpeg_mux_filesize",
        "ffmpeg_mux_rescale",
        "ffmpeg_mux_write",
        "ffmpeg_mux_thread_open",
        "ffmpeg_mux_thread_close",
    ),
    "report": (
        "ffmpeg_mux_latency",
        "ffmpeg_mux_report",
    ),
    "lifecycle": (
        "ffmpeg_mux_sdp",
        "ffmpeg_mux_header",
        "ffmpeg_mux_stream_init",
        "ffmpeg_mux_trailer",
        "ffmpeg_mux_release",
    ),
})
