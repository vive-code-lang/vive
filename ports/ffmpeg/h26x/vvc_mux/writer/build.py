"""Install the Surface VVC decoder configuration record writer."""
from pathlib import Path
from shutil import copyfile

HERE = Path(__file__).resolve().parent
ROOTS = ("mux_vvc_write",)


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_vvc_mux_writer.h", "vvc_mux_writer.h"):
        copyfile(HERE / name, out / name)
    source = HERE / "writer.vive"
    return [(source, ROOTS, (source,))]
