"""Build the filter-graph input device."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
MODULES = {"label": ("lavfi_label",), "graph": ("lavfi_open", "lavfi_close"), "packet": ("lavfi_packet",)}


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE / "vive_lavfi.h", out / "vive_lavfi.h")
    groups = [(HERE / (name + ".vive"), names, () if name == "label" else (HERE / (name + ".vive"),))
              for name, names in MODULES.items()]
    return archive_exports(out, native, runtime, cc, "vive_lavfi.h", "libvive_lavfi.a", groups)
