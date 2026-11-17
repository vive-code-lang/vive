"""Build the shared P/B skip and motion writeback paths of the H.264 decoder."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from bsf import annexb_build
from h26x.avc_cavlc_intra.build import FLAGS

SKIP = ("avc_decode_skip",)
WRITEBACK = ("avc_write_motion_list", "avc_write_direct")


def library(out, native, cc, runtime, flags=()):
    out.mkdir(parents=True, exist_ok=True)
    header = "vive_avc_skip.h"
    for name in (header, "avc_skip_adapter.h", "avc_skip_host.h",
                 "writeback_api.h", "writeback_adapter.h"):
        copyfile(HERE / name, out / name)
    skip = HERE / "skip.vive"
    groups = [(HERE / "writeback.vive", WRITEBACK, ()), (skip, SKIP, (skip,))]
    return archive_exports(out, native, runtime, cc, header, "libvive_avc_skip.a", groups, flags)


if __name__ == "__main__":
    def standalone(out, core, native, cc, flags, local):
        return library(out, native, cc, core / "runtime", flags)

    args = annexb_build.options(HERE, __doc__)
    annexb_build.registered(args, HERE, FLAGS, standalone, version3=False)
