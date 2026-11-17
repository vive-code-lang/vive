"""Compile the registered VP8 macroblock header, motion and residual readers."""
from pathlib import Path
from shutil import copyfile
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.local_exports import archive_exports

MODULES = {
    "header.vive": "vp8_native_mb_header",
    "motion.vive": "vp8_native_inter_mvs",
    "residual.vive": "vp8_native_mb_coefficients",
}
ROOTS = tuple(MODULES.values())


def library(out, compiler, cc, runtime):
    out.mkdir(parents=True, exist_ok=True)
    copyfile(HERE.parent / "native_cursor.h", out / "native_cursor.h")
    for header in HERE.glob("*.h"):
        copyfile(header, out / header.name)
    return archive_exports(out, compiler, runtime, cc, "vp8_tokens.h", "libvive_vp8_native_tokens.a",
                           [(HERE / name, (root,), ()) for name, root in MODULES.items()])
