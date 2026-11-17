"""Checked FFmpeg command progress and stream maps."""
from fftools.command_package import command_package

package = command_package("command_report", "ffmpeg", {
    "progress": ("ffmpeg_progress_report",),
    "maps": ("ffmpeg_report_maps",),
})
