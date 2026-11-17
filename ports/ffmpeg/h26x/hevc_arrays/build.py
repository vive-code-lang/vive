"""Build the checked HEVC sequence activation and per-picture storage plan."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.hevc_parser.build import FLAGS

ROOTS = ("hevc_release_arrays", "hevc_activate_sps")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ("vive_hevc_arrays.h", "hevc_arrays_adapter.h"):
        copyfile(HERE / name, out / name)
    module = HERE / "arrays.vive"
    return archive_exports(out, native, runtime, cc, "vive_hevc_arrays.h", "libvive_hevc_arrays.a",
                           [(module, (*ROOTS, "hevc_picture_geometry"), (module,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
