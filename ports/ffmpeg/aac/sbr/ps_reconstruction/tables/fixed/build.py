"""Surface roots for the fixed-point parametric-stereo startup tables."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = tuple("aac_ps_tables_fixed_" + name for name in ("smooth", "mix", "delays", "filter"))


def groups():
    yield HERE / "tables.vive", ROOTS, ()


def install(out):
    for name in ("vive_aac_ps_tables_fixed.h", "psr_tables_fixed_adapter.h"):
        copyfile(HERE / name, out / name)
