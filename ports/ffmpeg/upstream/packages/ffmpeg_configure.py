"""Checked configuration and graph setup for the registered ffmpeg command."""
from fftools.command_package import command_package

package = command_package("configure", "ffmpeg_opt", {"configure": ("ffmpeg_configure",)})
