"""Use the complementary-shift generator from the original Core optimization study."""
import runpy
from pathlib import Path


def write_source(root: Path, work: Path) -> Path:
    fixture = runpy.run_path(str(root / "core/bench/masked-rotate/check.py"))["fixture"]
    entry = work / "rotate.vive"
    entry.write_text(fixture(32, "shl", "shr"))
    return entry
