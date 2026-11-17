"""Checked FFmpeg terminal, signal and benchmark policies."""
from fftools.command_package import command_package

package = command_package("process_control", "ffmpeg", {"control": (
    "ffmpeg_interrupt_requested",
    "ffmpeg_signal_forces_exit",
    "ffmpeg_console_event",
    "ffmpeg_terminal_init",
    "ffmpeg_read_key",
    "ffmpeg_benchmark_sample",
)}, value_roots=(
    "ffmpeg_interrupt_requested", "ffmpeg_signal_forces_exit",
))
