from pathlib import Path


def write_source(root: Path, work: Path) -> Path:
    source = root / "benchmarks/studies/ffmpeg/reservation_products/video/vp6-diagonal/source/ports/ffmpeg/vp6/models/four_tap.vive"
    program = work / "four_tap.vive"
    program.write_text(source.read_text().replace("import storage\n", "", 1))
    return program
