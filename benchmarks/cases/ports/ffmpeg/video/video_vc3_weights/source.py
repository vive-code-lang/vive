"""Materialize the historical weight map for the shared storage-directive adapter."""
from pathlib import Path


def write_source(root: Path, work: Path) -> Path:
    source = root / "benchmarks/studies/ffmpeg/reservation_products/video/vc3-weights/source/ports/ffmpeg/dnxhd/quant.vive"
    program = work / "quant.vive"
    program.write_text(source.read_text().replace("import storage\n", "", 1))
    return program
