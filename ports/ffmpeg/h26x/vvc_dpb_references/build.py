"""Build VVC decoded-picture reference list construction."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vdr_slice", "vdr_frame")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vvc_dpb_references.h", "vvc_reference_adapter.h"):
        copyfile(HERE / name, link / name)
    return archive_exports(link, compiler, runtime, cc, "vive_vvc_dpb_references.h", "libvive_vvc_dpb_references.a",
                           ((HERE / "lists.vive", ROOTS, (HERE / "lists.vive",)),
                            (HERE / "poc.vive", ("vdr_short_poc",), ())))
