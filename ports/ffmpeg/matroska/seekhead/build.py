"""Build the registered Matroska SeekHead and deferred cue walkers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("mkv_seekhead_execute", "mkv_seekhead_entries", "mkv_seekhead_cues")


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "mkv_seekhead.h", link / "mkv_seekhead.h")
    source = HERE / "index.vive"
    ambient = HERE.parents[3] / "core/std/ambient_f64.vive"
    return archive_exports(link, native, runtime, cc, "mkv_seekhead.h", "libvive_mkv_seekhead.a",
                           ((source, ROOTS, (source, ambient)),), ("-fno-fast-math", "-frounding-math"))
