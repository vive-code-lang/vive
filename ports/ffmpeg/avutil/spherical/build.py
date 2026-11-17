"""Build the public spherical mapping helpers and their permanent projection names."""
from pathlib import Path
from shutil import copyfile
from avutil.local_exports import archive_exports
from avutil.name_catalog import catalog_header

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "projection.vive"
NAMES = {"spherical_name": "av_catalog_offset", "spherical_from_name": "av_catalog_prefix"}
BOUNDS = ("spherical_tile", "spherical_defaults")
ROOTS = (*NAMES, *BOUNDS)


def library(out, native, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_spherical.h", "spherical_adapter.h"):
        copyfile(HERE / name, out / name)
    (out / "spherical_catalog.h").write_text(catalog_header(native, SOURCE, "spherical"))
    return archive_exports(out, native, runtime, cc, "vive_spherical.h", "libvive_spherical.a",
                           [(HERE.parent / "name_catalog.vive", tuple(NAMES), ()), (SOURCE, BOUNDS, ())],
                           procedures=NAMES)
