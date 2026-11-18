"""Build FFmpeg's VVC derived parameter-set operations."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ('vvc_ps_weights', 'vvc_ps_boundaries', 'vvc_ps_weight_table', 'vvc_ps_frame', 'vvc_ps_release')

def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    for name in ('vive_vvc_derived_ps.h', 'vvc_derived_ps_weights.h', 'vvc_derived_ps_adapter.h'):
        copyfile(HERE / name, out / name)
    source = HERE / "picture.vive"
    return archive_exports(out, native, runtime, cc, "vive_vvc_derived_ps.h", "libvive_vvc_derived_ps.a",
                           [(source, ROOTS, (source,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
