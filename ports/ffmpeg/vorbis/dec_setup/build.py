"""Sources and FFmpeg hooks for the checked Vorbis I decoder setup."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
READER = HERE / "reader.vive"
MODULES = {
    "books": ("vds_books", "vds_expand_vectors"),
    "floors": ("vds_floors", "vds_floor_one", "vds_floor_zero", "vds_floor_posts", "vds_floor_map"),
    "configuration": ("vds_time_domains", "vds_residues", "vds_mappings", "vds_modes"),
    "lifecycle": ("vds_ident", "vds_setup", "vds_free", "vds_open", "vds_flush"),
}
GROUPS = [(source, names, (source, READER))
          for module, names in MODULES.items()
          for source in (HERE / f"{module}.vive",)]
HEADERS = tuple(HERE / name for name in
                ("vorbis_dec_setup_abi.h", "vorbis_dec_setup.h", "vds_books.h", "vds_floors.h"))
