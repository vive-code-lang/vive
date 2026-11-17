"""Build tile geometry and transform-address lookup tables in checked Surface."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parameters.build import FLAGS

GEOMETRY = ("hevc_tile_axes", "hevc_tile_scan",
            "hevc_tile_origins", "hevc_transform_scan")
ROOTS = (*GEOMETRY, "hevc_tile_setup")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for header in ("vive_hevc_tiles.h", "tiles_adapter.h"):
        copyfile(HERE / header, out / header)
    setup = HERE / "setup.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_tiles.h", "libvive_hevc_tiles.a",
                           [(HERE / "tiles.vive", GEOMETRY, ()),
                            (setup, ("hevc_tile_setup",), (setup,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
