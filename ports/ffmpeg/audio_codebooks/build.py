"""Compile the static DCA, On2 AVC and Vorbis tables for their native FFmpeg objects."""
from pathlib import Path
from .images import materialize

HERE = Path(__file__).resolve().parent
UNITS = ("dcadata", "on2avcdata", "vorbis_data")


def library(out, native, cc, runtime):
    return materialize(out / "audio_codebooks", native, (HERE / (unit + ".vive") for unit in UNITS))
