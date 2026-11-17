"""Build the HEVC parameter set and reference picture set syntax workers."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("hps_vps", "hps_sps", "hps_pps", "hps_st_ref_pic_set")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_cbs_ps.h"
    for name in (header, "hevc_ps_members.inc", "hevc_ps_template.h", "hevc_ps_adapter.h"):
        copyfile(HERE / name, out / name)
    grants = (HERE / "fields.vive",)
    return archive_exports(out, native, runtime, cc, header, "libvive_hevc_cbs_ps.a", (
        (HERE / "timing.vive", ("hps_profile_bit",), ()),
        (HERE / "parameters.vive", ROOTS[:3], grants),
        (HERE / "references.vive", ROOTS[3:], grants),
    ))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
