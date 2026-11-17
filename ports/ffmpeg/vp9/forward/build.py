from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from vpx_range.bindings import install_cursor

ROOTS = ("vp9_forward_header",)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    install_cursor(out)
    header = "vp9_forward.h"
    for name in (header, "vp9_forward_host.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_forward.a",
                           [(HERE / "header.vive", ROOTS, ())])
