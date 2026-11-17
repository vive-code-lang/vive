"""Build FFmpeg's AVC coded-bitstream unit and parameter-set lifecycle."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
UNITS = ("avc_cbs_syntax", "avc_cbs_unit")
STATE = ("avc_cbs_discard", "avc_cbs_finish")
ROOTS = UNITS + STATE


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_cbs.h"
    for name in (header, "avc_cbs_unit_adapter.h"):
        copyfile(HERE / name, link / name)
    units, state = HERE / "units.vive", HERE / "state.vive"
    return archive_exports(link, compiler, runtime, cc, header, "libvive_avc_cbs.a",
                           ((units, UNITS, (units,)), (state, STATE, (state,))))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
