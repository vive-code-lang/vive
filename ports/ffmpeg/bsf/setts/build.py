"""Build the checked timestamp, packet lookahead and expression policy."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("bsf_setts_prepare", "bsf_setts_config", "bsf_setts_packet")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_bsf_setts.h"
    for name in (header, "setts_adapter.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "setts.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_bsf_setts.a",
                           [(source, ROOTS, (source,))], flags=("-frounding-math",))
