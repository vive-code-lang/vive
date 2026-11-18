"""Checked Vorbis residue classification, vector reads and pass scheduling."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "decode.vive"
GROUPS = ((SOURCE, ("vdr_decode",), (SOURCE,)),)
HEADERS = tuple(HERE / name for name in ("vorbis_dec_residue.h", "vorbis_dec_residue_abi.h"))
