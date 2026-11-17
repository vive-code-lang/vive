"""Build the Surface VVC video usability, buffer and timing syntax."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
TIMING = ("vvt_dpb", "vvt_general", "vvt_ols", "vvt_range_extension")
VUI = ("vvt_vui_default", "vvt_payload")
ROOTS = TIMING + VUI


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_vvc_cbs_timing.h"
    for name in (header, "vvc_timing_adapter.h", "vvc_timing_members.inc"):
        copyfile(HERE / name, out / name)
    for name in ("syntax_member.h", "syntax_field.h"):
        copyfile(HERE.parent / "cbs" / name, out / name)
    timing, vui, fields = [HERE / name for name in ("timing.vive", "vui.vive", "fields.vive")]
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vvc_cbs_timing.a", (
        (timing, (*TIMING, "vvt_first_layer"), (timing, fields)),
        (vui, (*VUI, "vvt_vui", "vvt_payload_extension"), (vui, fields)),
    ))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    print(library(args.output.resolve(), args.core / ".lake/build/bin/nativeC", args.cc, args.core / "runtime"))
