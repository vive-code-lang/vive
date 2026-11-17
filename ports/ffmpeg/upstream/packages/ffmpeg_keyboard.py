"""Checked interactive filter commands, terminal key dispatch and polling."""
from fftools.command_package import command_package

package = command_package("keyboard", "ffmpeg", {"keyboard": ("ffmpeg_keyboard",)})
