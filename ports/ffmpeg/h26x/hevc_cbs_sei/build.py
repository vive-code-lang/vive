"""Build the HEVC SEI payload syntax shared by the CBS reader and writer."""
import argparse
import os
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
FAMILIES = {
    "timing": ("buffering_period", "pic_timing", "time_code"),
    "appearance": ("film_grain", "pan_scan", "orientation", "alpha", "recovery"),
    "references": ("active_parameters", "picture_hash", "reference_displays"),
}
ROOTS = tuple("hsei_" + name for group in FAMILIES.values() for name in group)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    header = "vive_hevc_cbs_sei.h"
    for name in (header, "hevc_cbs_sei_adapter.h", "hevc_cbs_sei_template.h"):
        copyfile(HERE / name, link / name)
    for name in ("members", "payloads"):
        copyfile(HERE / (name + ".inc"), link / ("hevc_cbs_sei_" + name + ".inc"))
    groups = []
    for module, names in FAMILIES.items():
        source = HERE / (module + ".vive")
        roots = tuple("hsei_" + name for name in names)
        if module == "references":
            roots += ("hsei_mantissa_bits",)
        groups.append((source, roots, (HERE / "fields.vive", HERE / "state.vive")))
    return archive_exports(link, compiler, runtime, cc, header, "libvive_hevc_cbs_sei.a", groups)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--core", type=Path, default=HERE.parents[3] / "core")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = cli.parse_args()
    print(library(a.output.resolve(), a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime"))
