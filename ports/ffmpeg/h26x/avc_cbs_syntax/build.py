"""Build FFmpeg's AVC NAL header, trailing bits and auxiliary unit syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("avcs_header", "avcs_trailing", "avcs_aux")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_cbs_syntax.h"
    for name in (header, "avc_syntax_adapter.h"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parent / "cbs/syntax_field.h", link / "syntax_field.h")
    nal = HERE / "nal.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_avc_cbs_syntax.a",
                           ((nal, (*ROOTS, "avcs_allowed"), (nal,)),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
