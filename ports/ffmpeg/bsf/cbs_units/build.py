"""Build the registered coded-bitstream unit filters."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
UNITS = ("cbs_units_init", "cbs_units_packet")
TRACE = ("cbs_trace_init", "cbs_trace_packet")
PPS = ("cbs_pps_init", "cbs_pps_packet")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    groups = []
    for name, roots in (("units", UNITS), ("trace", TRACE + ("cbs_trace_fields",)), ("pps", PPS)):
        module = HERE / (name + ".vive")
        groups.append((module, roots, (module, HERE / "job.vive")))
    return archive_exports(out, native, runtime, cc, "vive_cbs_units.h",
                           "libvive_cbs_units.a", groups)
