"""Build the VVC decoded picture buffer storage."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vds_unref", "vds_clear", "vds_alloc", "vds_missing", "vds_fill_bytes", "vds_fill_words")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_dpb_storage.h"
    copyfile(HERE / header, link / header)
    copyfile(HERE / "adapter.h", link / "vvc_dpb_storage_adapter.h")
    storage = HERE / "storage.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_dpb_storage.a",
                           ((storage, ROOTS, (storage,)), (storage, ("vds_flags",), ())))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
