"""Build the shared RealMedia SIPR nibble reorderer."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("rm_sipr_reorder",)


def library(link, native, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "rm_sipr.h", link / "rm_sipr.h")
    return archive_exports(link, native, runtime, cc, "rm_sipr.h", "libvive_rm_sipr.a",
                           ((HERE / "reorder.vive", ROOTS, ()),))
