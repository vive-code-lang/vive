"""Checked mux worker and packet flow in the registered ffmpeg command."""
from fftools.command_package import command_package

package = command_package("mux", "ffmpeg_mux", {'worker': ('ffmpeg_mux_worker',), 'packets': ('ffmpeg_mux_filter',)})
