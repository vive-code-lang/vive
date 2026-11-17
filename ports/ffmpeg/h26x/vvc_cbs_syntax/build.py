"""Build FFmpeg's VVC NAL, profile, extension and auxiliary syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("vvcsyn_alignment", "vvcsyn_header", "vvcsyn_tier", "vvcsyn_ext", "vvcsyn_aux")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cbs_syntax.h"
    for name in (header, "vvc_syntax_members.inc", "vvc_syntax_adapter.h", "vvc_syntax_template.h"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parent / "cbs/syntax_field.h", link / "syntax_field.h")
    copyfile(HERE.parent / "cbs/syntax_member.h", link / "syntax_member.h")
    nal = HERE / "syntax.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_vvc_cbs_syntax.a",
                           ((nal, (*ROOTS, "vvcsyn_padding"), (nal, HERE / "fields.vive")),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
