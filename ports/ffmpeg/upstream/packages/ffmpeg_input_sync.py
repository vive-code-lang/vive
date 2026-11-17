"""Checked start-time correction and -isync input alignment in the ffmpeg command."""
from fftools.command_package import command_package

package = command_package("input_sync", "ffmpeg_opt", {"sync": ("ffmpeg_input_starts", "ffmpeg_input_sync")})
