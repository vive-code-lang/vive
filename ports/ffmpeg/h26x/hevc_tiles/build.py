"""Build tile geometry and transform-address lookup tables in checked Surface."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parameters.build import FLAGS

ROOTS = ("hevc_tile_axis", "hevc_tile_column_index", "hevc_tile_scan",
         "hevc_tile_origins", "hevc_transform_scan")


def library(out, native, cc, runtime, flags=()):
    return archive_exports(out, native, runtime, cc, "vive_hevc_tiles.h", "libvive_hevc_tiles.a",
                           [(HERE / "tiles.vive", ROOTS, ())], flags,
                           headers=(HERE / name for name in ("vive_hevc_tiles.h", "tiles_adapter.h")))


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
