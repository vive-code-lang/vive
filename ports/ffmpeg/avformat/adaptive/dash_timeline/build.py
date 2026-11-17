"""Build the DASH timeline and live segment selection."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = tuple("dash_timeline_" + name for name in
              ("start", "next", "current", "minimum", "maximum", "parse_field"))


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    source = HERE / "timeline.vive"
    return archive_exports(out, native, runtime, cc, "vive_dash_timeline.h",
                           "libvive_dash_timeline.a", [(source, ROOTS, (source,))])
