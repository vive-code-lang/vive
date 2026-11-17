"""Build the VVC decoder with VVC coding-tree entry and neighbours."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

GROUPS = (('driver.vive', ('vvc_ctu_decode', 'vvc_ctu_release'), True), ('neighbours.vive', ('vvc_ctu_neighbours', 'vvc_cu_neighbours', 'vvc_ctu_rice_initial', 'vvc_ctu_qp'), False))
ROOTS = tuple(name for _, names, _ in GROUPS for name in names)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_ctu_driver.h", "vvc_ctu_driver_adapter.h"):
        copyfile(HERE / name, out / name)
    sources = [(HERE / file, names, (HERE / file,) if foreign else ()) for file, names, foreign in GROUPS]
    return archive_exports(out, native, runtime, cc, "vive_vvc_ctu_driver.h", "libvive_vvc_ctu_driver.a", sources, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
