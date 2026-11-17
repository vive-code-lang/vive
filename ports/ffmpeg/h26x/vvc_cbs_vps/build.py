"""Build FFmpeg's VVC video parameter set."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvps_vps",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cbs_vps.h"
    for name in (header, "vvc_vps_members.inc", "vvc_vps_adapter.h"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parent / "cbs/syntax_field.h", link / "syntax_field.h")
    copyfile(HERE.parent / "cbs/syntax_member.h", link / "syntax_member.h")
    copyfile(HERE.parent / "cbs/syntax_record.h", link / "syntax_record.h")
    nal = HERE / "vps.vive"
    layers = HERE / "layers.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_cbs_vps.a",
                           ((nal, ROOTS, (nal, layers, HERE / "fields.vive")),
                            (layers, ("vvps_multilayer",), ()),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
