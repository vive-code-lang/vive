"""Materialize the historical FFmpeg floating-point callback for both compilers."""
from pathlib import Path
import tarfile


def write_source(root: Path, work: Path) -> Path:
    archived = root / "core/bench/ieee/cost/inputs/fir.tar.gz"
    with tarfile.open(archived) as source:
        for name in ("floating.vive", "scalar.vive", "fp_ops.vive", "clock.vive"):
            original = source.extractfile(name).read().decode()
            (work / name).write_text(original.removeprefix("import storage\n"))
    entry = work / "linear.vive"
    entry.write_text((root / "benchmarks/cases/ports/ffmpeg/audio/audio_fir/linear.vive").read_text())
    return entry
