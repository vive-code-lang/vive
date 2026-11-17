"""Build FFmpeg's AVC coded-bitstream SEI messages."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
TIMING = ("avsei_buffering_period", "avsei_pic_timing")
MESSAGES = ("avsei_pan_scan_rect", "avsei_recovery_point", "avsei_film_grain", "avsei_frame_packing", "avsei_display_orientation")
ROOTS = TIMING + MESSAGES


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_cbs_sei.h"
    for name in (header, "avc_sei_syntax_adapter.h", "avc_sei_members.inc"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parent / "cbs/syntax_field.h", link / "syntax_field.h")
    fields, timing, messages = (HERE / fn for fn in ("fields.vive", "timing.vive", "messages.vive"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_avc_cbs_sei.a", (
        (timing, (*TIMING, "avsei_clock_count"), (timing, fields)),
        (messages, MESSAGES, (messages, timing, fields)),
    ))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
