"""Checked VCD, SVCD, DVD and DV target settings and frame-norm inference."""
from fftools.command_package import command_package

package = command_package("target_presets", "ffmpeg_opt", {"target": ("ffmpeg_target",)})
