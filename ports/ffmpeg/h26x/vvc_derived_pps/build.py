"""Build VVC with checked picture parameter geometry, slice maps and PPS retention."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

GEOMETRY = ("vvc_pps_extent", "vvc_pps_axis", "vvc_pps_raster", "vvc_pps_chroma")
LIFETIME = ("vvc_pps_decode", "vvc_pps_release")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    header = "vive_vvc_derived_pps.h"
    copyfile(HERE / header, out / header)
    copyfile(HERE / "adapter.h", out / "vvc_derived_pps_adapter.h")
    decode = HERE / "decode.vive"
    return archive_exports(out, native, runtime, cc, header, "libvive_vvc_derived_pps.a",
                           [(HERE / "geometry.vive", GEOMETRY, ()),
                            (decode, LIFETIME, (decode, HERE / "map.vive"))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
