"""Checked input acquisition, probing, options and seek setup for the real ffmpeg command."""
from fftools.command_package import command_package

package = command_package("input_open", "ffmpeg_demux", {"open": ("ffmpeg_input_open",)})
