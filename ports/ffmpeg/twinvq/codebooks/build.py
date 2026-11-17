"""Restore TwinVQ's contiguous record and the codec tables from checked words."""
from pathlib import Path
from audio_codebooks.images import materialize, single_table

HERE = Path(__file__).resolve().parent
UNITS = {
    "metasound_data": "metasound", "metasound_twinvq_data": "twinvq",
    "twinvq_data": "twinvqdec", "ralfdata": "ralf",
}
MEMBERS = "twinvq_members"


def banks(layout):
    # The RALF decoder selects one of three independently indexed VLC banks.
    if layout.name == "long_codes_def":
        return [(f"long_codes_bank_{i}", layout.shape[1:]) for i in range(layout.shape[0])]
    return single_table(layout)


def library(out, native, cc, runtime):
    return materialize(out / "twinvq_codebooks", native, (HERE / (unit + ".vive") for unit in UNITS),
                       banks=banks, members=MEMBERS)
