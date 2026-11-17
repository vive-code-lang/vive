"""Build the registered Argonaut CVG input and output roots."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
INPUT = ("cvg_probe", "cvg_header", "cvg_packet", "cvg_seek")
OUTPUT = ("cvg_write_init", "cvg_write_header", "cvg_write_packet", "cvg_write_trailer")


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_cvg.h", out / "vive_cvg.h")
    modules = [(HERE / (name + ".vive"), roots) for name, roots in (("input", INPUT), ("output", OUTPUT))]
    return archive_exports(out, native, runtime, cc, "vive_cvg.h", "libvive_cvg.a",
                           [(source, roots, (source,)) for source, roots in modules])
