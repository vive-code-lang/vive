"""Build the DASH segment-name template implementation."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("dash_template_fill",)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    source = HERE / "template.vive"
    return archive_exports(out, native, runtime, cc, "vive_dash_template.h",
                           "libvive_dash_template.a", [(source, ROOTS, (source,))])
