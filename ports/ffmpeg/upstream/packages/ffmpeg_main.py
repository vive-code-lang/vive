"""Checked dispatch, worker wait loop, trailer draining and status propagation."""
from fftools.command_package import command_package

package = command_package("main", "ffmpeg", {"command": ("ffmpeg_run",)})
