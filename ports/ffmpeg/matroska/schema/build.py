"""Build the Matroska EBML schema and lifetime walkers."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
LOOKUP = ("mkv_schema_index", "mkv_schema_level")
WALK = ("mkv_schema_nest", "mkv_schema_release")
ROOTS = (*LOOKUP, *WALK)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_schema.h", link / "mkv_schema.h")
    table, walk = HERE / "table.vive", HERE / "walk.vive"
    groups = ((table, ("mkv_schema_id_width", *LOOKUP), (table,)), (walk, WALK, (walk,)))
    return archive_exports(link, native, runtime, cc, "mkv_schema.h", "libvive_mkv_schema.a", groups)
