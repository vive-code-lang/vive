"""Checked timestamp discontinuity, wrap and invalid-time handling in the ffmpeg input worker."""
from fftools.command_package import command_package

package = command_package("demux_timestamps", "ffmpeg_demux", {"timestamps": ("ffmpeg_demux_order",)})
