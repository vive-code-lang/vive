"""Build the DASH segment list and timeline output."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("dash_segments_window", "dash_segments_output", "dash_segments_time")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    source = HERE / "segments.vive"
    return archive_exports(out, native, runtime, cc, "vive_dash_segments.h",
                           "libvive_dash_segments.a", [(source, ROOTS, (source,))])
