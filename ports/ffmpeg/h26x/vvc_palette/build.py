"""Build VVC palette coding, predictor reuse and escape samples."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.vvc_itx.build import FLAGS

ROOTS = ("vvc_palette_decode", "vvc_palette_paint")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_vvc_palette.h", "vvc_palette_adapter.h"):
        copyfile(HERE / name, out / name)
    decode, scan, entries = (HERE / name for name in ("decode.vive", "scan.vive", "entries.vive"))
    return archive_exports(out, native, runtime, cc, "vive_vvc_palette.h", "libvive_vvc_palette.a",
                           [(decode, (ROOTS[0],), (decode, scan, entries)),
                            (scan, (ROOTS[1], "vvc_palette_position"), (scan,))], flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
