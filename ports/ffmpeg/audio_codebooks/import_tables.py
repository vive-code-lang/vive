"""Regenerate the checked codec tables from the FFmpeg 8.1.1 C declarations."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from audio_codebooks.build import UNITS
from audio_codebooks.source import cli, import_package


def generate(ffmpeg, config, clang, dest):
    """Import DCA, On2 AVC and Vorbis static data."""
    import_package(ffmpeg, config, clang, dest, "audio-codebooks", "use checked audio codebooks",
                   "audio_codebooks/on2avcdata_0.h", {unit + ".c": unit for unit in UNITS})


if __name__ == "__main__":
    cli(generate, HERE)
