"""Build the VVC decoder with VVC transform-unit syntax."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

GROUPS = (('syntax.vive', ('vvc_ctu_add_tu', 'vvc_ctu_add_tb', 'vvc_ctu_chroma_offsets', 'vvc_ctu_transform', 'vvc_ctu_isp_parts'), True),)
ROOTS = tuple(name for _, names, _ in GROUPS for name in names)


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_ctu_transform.h", "vvc_ctu_transform_adapter.h"):
        copyfile(HERE / name, out / name)
    sources = [(HERE / file, names, (HERE / file,) if foreign else ()) for file, names, foreign in GROUPS]
    return archive_exports(out, native, runtime, cc, "vive_vvc_ctu_transform.h", "libvive_vvc_ctu_transform.a", sources, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
