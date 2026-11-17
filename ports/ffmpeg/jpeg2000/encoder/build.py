"""Checked components of FFmpeg's built-in JPEG 2000 encoder."""
from pathlib import Path
import shutil

from avutil.local_exports import archive_exports
from .tier1.build import GROUPS as CODEBLOCKS
from .tier2.build import GROUPS as PACKETS

HERE = Path(__file__).resolve().parent
FRAME = HERE / "frame.vive"
RATES = HERE / "rates.vive"
CORE = HERE.parents[3] / "core"
GROUPS = ((FRAME, ("j2ke_frame", "j2ke_copy"), (FRAME,)),
          (RATES, ("j2ke_rates",), (RATES, CORE / "std/ambient_f64.vive")),
          *CODEBLOCKS, *PACKETS)
ROOTS = tuple(root for _, roots, _ in GROUPS for root in roots)


def library(link, compiler, cc, runtime):
    link.mkdir(exist_ok=True, parents=True)
    for header in HERE.rglob("*.h"):
        shutil.copyfile(header, link / header.name)
    return archive_exports(link, compiler, runtime, cc, "j2ke.h", "libvive_j2k_encoder.a", GROUPS)
