"""Checked stream iteration, frame metadata and process release for ffmpeg."""
from fftools.command_package import command_package

package = command_package("command_data", "ffmpeg", {"data": (
    "ffmpeg_next_stream",
    "ffmpeg_frame_data",
    "ffmpeg_options_used",
    "ffmpeg_command_close",
)})
