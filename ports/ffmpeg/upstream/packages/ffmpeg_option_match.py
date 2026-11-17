"""Checked per-stream options, view selectors, video synchronization and codec lookup."""
from fftools.command_package import command_package

package = command_package("option_match", "ffmpeg_opt", {"options": ('ffmpeg_match_option', 'ffmpeg_find_codec', 'ffmpeg_parse_view', 'ffmpeg_vsync_name')})
