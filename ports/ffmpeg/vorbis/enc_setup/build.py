"""Native Vorbis encoder preset construction and the three setup packets."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
TABLES = HERE / "tables.vive"
LIFECYCLE = HERE / "lifecycle.vive"
GROUPS = (
    (HERE / "headers.vive", ("ves_headers",), ()),
    (TABLES, ("ves_lengths", "ves_vectors", "ves_floor_rows", "ves_floor_books",
              "ves_residue_books", "ves_limits"), (TABLES,)),
    (LIFECYCLE, ("ves_open", "ves_close"), (LIFECYCLE, TABLES)),
)
HEADERS = (HERE / "vorbis_enc_setup.h", HERE / "ves_abi.h")
