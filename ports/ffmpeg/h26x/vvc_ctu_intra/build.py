"""Build the VVC decoder with VVC intra coding-unit syntax."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

GROUPS = (('angles.vive', ('vvc_ctu_luma_candidate', 'vvc_ctu_chroma_mode'), False), ('modes.vive', ('vvc_ctu_intra_y', 'vvc_ctu_intra_c'), True), ('transforms.vive', ('vvc_ctu_lfnst', 'vvc_ctu_mts'), True))
ROOTS = ("vvc_ctu_intra_y", "vvc_ctu_intra_c", "vvc_ctu_lfnst", "vvc_ctu_mts")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_ctu_intra.h", "vvc_ctu_intra_adapter.h"):
        copyfile(HERE / name, out / name)
    sources = [(HERE / file, names, (HERE / file,) if foreign else ()) for file, names, foreign in GROUPS]
    return archive_exports(out, native, runtime, cc, "vive_vvc_ctu_intra.h", "libvive_vvc_ctu_intra.a", sources, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
