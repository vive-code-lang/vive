"""Build the VVC decoder with VVC loop-filter block syntax."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

GROUPS = (('sao.vive', ('vvc_ctu_sao_source', 'vvc_ctu_sao_params'), True), ('alf.vive', ('vvc_ctu_alf_params', 'vvc_ctu_bind_deblock'), True))
ROOTS = tuple(name for _, names, _ in GROUPS for name in names)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_ctu_filters.h", "vvc_ctu_filters_adapter.h"):
        copyfile(HERE / name, out / name)
    sources = [(HERE / file, names, (HERE / file,) if foreign else ()) for file, names, foreign in GROUPS]
    return archive_exports(out, native, runtime, cc, "vive_vvc_ctu_filters.h", "libvive_vvc_ctu_filters.a", sources, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
