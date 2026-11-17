"""Checked demux worker and packet flow in the registered ffmpeg command."""
from fftools.command_package import command_package

package = command_package("demux", "ffmpeg_demux", {'worker': ('ffmpeg_demux_worker',), 'packets': ('ffmpeg_demux_send', 'ffmpeg_demux_flush')})
