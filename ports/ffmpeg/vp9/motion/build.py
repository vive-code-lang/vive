from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports
from vpx_range.bindings import install_cursor

ROOTS = ("vp9_motion_predict", "vp9_motion_adjust")


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    install_cursor(out)
    candidates = HERE / "candidates.vive"
    header = "vp9_motion.h"
    for name in (header, "vp9_motion_host.h"):
        copyfile(HERE / name, out / name)
    return archive_exports(out, compiler, runtime, cc, header, "libvive_vp9_motion.a",
                           [(candidates, ROOTS[:1], (candidates,)), (HERE / "entropy.vive", ROOTS[1:], ())])
