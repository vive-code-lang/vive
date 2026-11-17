"""Build the registered ADTS muxer's checked Surface callbacks."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("adts_mux_init", "adts_mux_packet", "adts_mux_tags")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_aac_adts_mux.h"
    for filename in (header, "adts_mux_adapter.h"):
        copyfile(HERE / filename, out / filename)
    source = HERE / "mux.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_aac_adts_mux.a",
                           ((source, (*ROOTS, "adts_mux_header"), (source,)),))
