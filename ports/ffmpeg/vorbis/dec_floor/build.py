"""Build the bitstream readers and spectral envelopes for both Vorbis floors."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "floors.vive"
GROUPS = [(SOURCE, ("vdf_floor0", "vdf_floor1"), (SOURCE,))]
HEADERS = (HERE / "vorbis_dec_floor.h", HERE / "vorbis_dec_floor_abi.h")
