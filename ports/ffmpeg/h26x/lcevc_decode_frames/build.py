"""Build FFmpeg's LCEVC-aware software frame allocation and post-processing handoff."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("lcdf_open", "lcdf_prepare", "lcdf_attach", "lcdf_sync", "lcdf_close")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_lcevc_decode_frames.h"
    for filename in (header, "lcevc_decode_frames_adapter.h"):
        copyfile(HERE / filename, link / filename)
    source = HERE / "frames.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_lcevc_decode_frames.a",
                           ((source, (*ROOTS, "lcdf_requested"), (source,)),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--native-c", type=Path)
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.native_c or a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
