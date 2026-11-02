"""Stage the original framehash packet procedure and its public decimal import."""
from pathlib import Path
import shutil


def write_source(root: Path, work: Path) -> Path:
    port = work/"ports/ffmpeg"
    entry = port/"hashenc/frame.vive"
    entry.parent.mkdir(parents=True, exist_ok=True)
    decimal = port/"avutil/decimal.vive"
    decimal.parent.mkdir(parents=True, exist_ok=True)
    study = root/"benchmarks/studies/ffmpeg/reservation_products/formats/checksum-muxers"
    shutil.copyfile(study/"source/frame.vive", entry)
    shutil.copyfile(root/"ports/ffmpeg/avutil/decimal.vive", decimal)
    return entry
