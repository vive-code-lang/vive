"""Build the AVC coded-bitstream slice header and reference syntax."""
import argparse
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("avcs_slice_header",)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_cbs_slice.h"
    for name in (header, "avc_slice_adapter.h", "avc_slice_template.h", "avc_slice_members.inc"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parent / "cbs/syntax_field.h", link / "syntax_field.h")
    slice, fields = HERE / "slice.vive", HERE / "fields.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_avc_cbs_slice.a",
                           ((slice, (*ROOTS, "avcs_cycle_width"), (slice, fields)),))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
