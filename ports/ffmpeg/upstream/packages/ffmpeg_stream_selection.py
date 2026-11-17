"""Checked automatic and explicit stream mapping in the registered ffmpeg muxer."""
from fftools.command_package import command_package

package = command_package("stream_selection", "ffmpeg_mux_init",
                          {"selection": ("ffmpeg_create_streams",)})
