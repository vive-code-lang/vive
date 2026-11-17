"""Checked stream-copy timestamps and final mux timestamp ordering."""
from fftools.command_package import command_package

package = command_package("mux_timestamps", "ffmpeg_mux", {"timestamps": ("ffmpeg_copy_packet", "ffmpeg_mux_order")})
