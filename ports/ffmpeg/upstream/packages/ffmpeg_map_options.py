"""Checked explicit stream selection, negative maps and optional-match policy."""
from fftools.command_package import command_package

package = command_package("map_options", "ffmpeg_opt", {"map": ("ffmpeg_map_option",)})
