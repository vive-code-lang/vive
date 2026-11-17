"""Build the packet-header provider shared by VP6, VP6F and VP6A."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vp6_frame_tag", "vp6_frame_header")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_vp6_header.h"
    for name in (header, "vp6_header_host.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "header.vive"
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp6header.a",
                           [(source, ROOTS, (source,))])
