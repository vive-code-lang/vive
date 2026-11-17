"""Build the AV1 NVDEC picture and tile-group policies."""
from pathlib import Path
from shutil import copyfile

from avutil.local_exports import archive_exports

HERE = Path(__file__).resolve().parent
PICTURE = ("av1_nv_begin", "av1_nv_extents", "av1_nv_cdef", "av1_nv_segments", "av1_nv_grain_plane")
TILES = ("av1_nv_slice",)
ROOTS = (*PICTURE, *TILES)


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("av1_nv_api.h", "av1_nv_adapter.h"):
        copyfile(HERE / name, out / name)
    units = [(HERE / "picture.vive", PICTURE), (HERE / "tiles.vive", TILES)]
    return archive_exports(out, compiler, runtime, cc, "av1_nv_api.h", "libvive_av1_nvdec.a",
                           [(source, names, (source,)) for source, names in units])
