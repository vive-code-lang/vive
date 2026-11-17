"""Build the registered hardware device and frame-context operations."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from avutil.name_catalog import catalog_header

HERE = Path(__file__).resolve().parent
WORKERS = {
    "registry": ("hwreg_parse", "hwreg_name", "hwreg_next"),
    "device": ("hwdev_alloc", "hwdev_destroy", "hwdev_initialize", "hwdev_create", "hwdev_derive",
               "hwdev_config", "hwdev_constraints", "hwdev_clear"),
    "frames": ("hframes_alloc", "hframes_release", "hframes_init", "hframes_get"),
    "mapping": ("hwmap_formats", "hwmap_transfer", "hwmap_release", "hwmap_create", "hwmap_map",
                "hwmap_derive", "hwmap_replace"),
}
ROOTS = tuple(symbol for module in WORKERS.values() for symbol in module)


def library(link, compiler, cc, runtime):
    link.mkdir(parents=True, exist_ok=True)
    for header in ("vive_hwcontext.h", "device_api.h", "frames_api.h", "mapping_api.h"):
        shutil.copyfile(HERE / header, link / header)
    (link / "hwdev_catalog.h").write_text(catalog_header(compiler, HERE / "registry.vive", "hwdev"))
    groups = []
    for module, names in WORKERS.items():
        source = HERE / (module + ".vive")
        grants = (source, HERE / "registry.vive") if module == "device" else (source,)
        groups.append((source, names, grants))
    return archive_exports(link, compiler, runtime, cc, "vive_hwcontext.h", "libvive_hwcontext.a", groups)
