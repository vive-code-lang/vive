"""Use the original registered stereo resampler output as the peak meter's input."""
from pathlib import Path
import tarfile

CASE = Path("benchmarks/cases/ports/ffmpeg/audio/stereo_peaks")
STREAMS = Path("benchmarks/studies/core/scoped_history/audio/products/fixtures/stream-pcm.tar.xz")


def write_source(root: Path, work: Path) -> Path:
    return root / CASE / "stereo_peaks.vive"


def write_fixtures(root: Path, work: Path, destination: Path) -> None:
    with tarfile.open(root / STREAMS) as streams:
        for bits in (16, 32):
            pcm = streams.extractfile(f"{bits}-64-1.pcm")
            (destination / f"pcm{bits}.bin").write_bytes(pcm.read())
