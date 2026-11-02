from pathlib import Path


def write_source(root: Path, work: Path) -> Path:
    source = root / "benchmarks/studies/ffmpeg/reservation_products/video/vp56-vector/source/ports/ffmpeg/vp56/resize/predictors.vive"
    program = work / "predictors.vive"
    program.write_text(source.read_text().replace("import storage\n", "", 1))
    return program
