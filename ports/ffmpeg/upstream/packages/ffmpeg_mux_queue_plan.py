"""Checked planning of stream synchronization queues during ffmpeg output setup."""
from fftools.command_package import command_package

package = command_package("mux_queue_plan", "ffmpeg_mux_init", {"plan": ("ffmpeg_queue_plan",)})
