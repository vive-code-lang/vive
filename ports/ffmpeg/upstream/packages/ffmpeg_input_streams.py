"""Checked demux stream admission, decoder registration and input filter bindings."""
from fftools.command_package import command_package

package = command_package("input_streams", "ffmpeg_demux", {"binding": ("ffmpeg_use_stream", "ffmpeg_stream_filter")})
