"""Regenerate the checked codec tables from the FFmpeg 8.1.1 C declarations."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from audio_codebooks.coding.build import UNITS
from audio_codebooks.source import cli, import_package


def generate(ffmpeg, config, clang, dest):
    """Import the selected FFmpeg speech and audio codebooks."""
    # Keep the AMR unpacking maps with their native frame offsetof expressions.
    import_package(ffmpeg, config, clang, dest, "audio-coding-tables", "use checked speech and audio codebooks",
                   "audio_coding_tables/dcahuff_0.h", {file: caller for file, (caller, _) in UNITS.items()},
                   exclude_prefixes=("order_MODE_",))


if __name__ == "__main__":
    cli(generate, HERE)
