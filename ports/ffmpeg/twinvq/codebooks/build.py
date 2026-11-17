"""Restore TwinVQ's contiguous record and the codec tables from checked words."""
from pathlib import Path
from audio_codebooks.images import materialize

HERE = Path(__file__).resolve().parent
UNITS = {
    "metasound_data": "metasound", "metasound_twinvq_data": "twinvq",
    "twinvq_data": "twinvqdec",
}
MEMBERS = "twinvq_members"


def library(out, native, cc, runtime):
    return materialize(out / "twinvq_codebooks", native, (HERE / (unit + ".vive") for unit in UNITS),
                       members=MEMBERS)
