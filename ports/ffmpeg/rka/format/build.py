"""Register RK Audio's probe, index, packet reader and seek callback."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
ROOTS = ("rka_probe", "rka_read_header", "rka_read_packet", "rka_read_seek")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "rka_format.h", out / "rka_format.h")
    copyfile(HERE / "registered.h", out / "rka_format_registered.h")
    source = HERE / "format.vive"
    return archive_exports(out, native, runtime, cc, "rka_format.h", "libvive_rka_format.a",
                           ((source, ROOTS, (source,)),))
