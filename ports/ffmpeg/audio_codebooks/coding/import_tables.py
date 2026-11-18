"""Regenerate the checked codec tables from the FFmpeg 8.1.1 C declarations."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from audio_codebooks.coding.build import UNITS
from audio_codebooks.source import cli, import_package


def selected(name):
    # AMR's checked decoder already owns these seven codebook and gain lookups.
    # Its bit-reordering maps use offsetof into the native frame layout.
    return not name.startswith("order_MODE_") and name not in {
        "base_five_table", "track_position", "qua_gain_pit", "qua_gain_code",
        "gains_MODE_4k75", "gains_high", "gains_low",
    }


def generate(ffmpeg, config, clang, dest):
    """Import the selected FFmpeg speech and audio codebooks."""
    import_package(ffmpeg, config, clang, dest, "audio-coding-tables", "use checked speech and audio codebooks",
                   "audio_coding_tables/dcahuff_0.h", {file: caller for file, (caller, _) in UNITS.items()},
                   select=selected)


if __name__ == "__main__":
    cli(generate, HERE)
