"""Checked option aliases, attachment and filtergraph ownership, stream IDs and time choices."""
from fftools.command_package import command_package

package = command_package("option_values", "ffmpeg_opt", {"values": (
    "ffmpeg_alias", "ffmpeg_option_text", "ffmpeg_option_stream_id",
    "ffmpeg_option_time", "ffmpeg_progress", "ffmpeg_default_option", "ffmpeg_vstats_filename",
)})
