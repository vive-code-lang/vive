"""Build the AVC coded-bitstream parameter-set syntax."""
import argparse
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("avcps_sps", "avcps_sps_extension", "avcps_pps")


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_cbs_parameters.h"
    for name in (header, "avc_parameters_adapter.h", "avc_parameters_template.h", "avc_parameter_members.inc"):
        copyfile(HERE / name, link / name)
    copyfile(HERE.parent / "cbs/syntax_field.h", link / "syntax_field.h")
    sets, fields, vui = (HERE / name for name in ("sets.vive", "fields.vive", "vui.vive"))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_avc_cbs_parameters.a", (
        (sets, ROOTS, (sets, fields, vui)), (vui, ("avcps_default_dpb",), ()),
    ))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
