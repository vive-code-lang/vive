"""Checked file overwrite and preset handling in the ffmpeg command."""
from fftools.command_package import command_package

package = command_package("option_files", "ffmpeg_opt", {"files": (
    "ffmpeg_overwrite", "ffmpeg_preset_line", "ffmpeg_preset",
)})
