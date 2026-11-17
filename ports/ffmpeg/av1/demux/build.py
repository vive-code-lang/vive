"""Build the shared AV1 elementary-stream header and both registered packet readers."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
COMMON = ("av1_demux_open", "av1_demux_close")
PACKETS = ("av1_annex_packet", "av1_low_overhead_packet")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    api = "av1_demux_api.h"
    for name in (api, "av1_demux_host.h", "av1_low_overhead_host.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "reader.vive"
    digit = ("av1_annex_digit",)
    groups = ((source, (*COMMON, *PACKETS), (source,)), (HERE.parents[1] / "av1_obu/annex.vive", digit, ()))
    return archive_exports(out, compiler, runtime, cc, api, "libvive_av1_demux.a", groups, value_roots=digit)
