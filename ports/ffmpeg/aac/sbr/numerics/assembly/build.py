"""Install both high-frequency assembly workers into the registered SBR provider."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
HEADER = "vive_aac_sbr_assembly.h"


def roots(kind):
    return (f"aac_sbr_assemble_{kind}",)


def groups():
    for kind in ("float", "fixed"):
        source = HERE / f"{kind}.vive"
        yield source, roots(kind), (HERE / "assemble.vive", source)


def install(out):
    for filename in (HEADER, "sbr_assembly_adapter.h"):
        copyfile(HERE / filename, out / filename)
