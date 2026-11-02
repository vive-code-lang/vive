"""Prepare the retained filter for the two public Core compilers."""
from pathlib import Path
import runpy


def write_source(root: Path, work: Path) -> Path:
    study = root / "benchmarks/studies/ffmpeg/reservation_products/filters/masked-difference"
    expand = runpy.run_path(str(study / "checked_rows.py"))["write_program"]
    return expand(study / "source/threshold_row.vive", work)
