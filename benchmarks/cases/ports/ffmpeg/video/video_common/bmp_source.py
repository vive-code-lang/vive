"""Stage the measured R24 encoder and its original imports from public Git."""
import json
from pathlib import Path
import sys


def write_source(root: Path, work: Path) -> Path:
    sys.path.insert(0, str(root))
    from benchmarks.studies.ffmpeg.prepare import stage_snapshot

    study = root / "benchmarks/studies/ffmpeg/reservation_products/images/bmp"
    profile = json.loads((study / "study.json").read_text())["sources"]["padded"]
    source = stage_snapshot(root, work, "bmp-r24", profile["base"], profile,
                            patches=[study / name for name in profile["patches"]])
    for module in (source / "core/std").glob("*.vive"):
        text = module.read_text()
        lines = text.splitlines(keepends=True)
        if "import storage\n" in lines:
            module.write_text("".join(line for line in lines if line != "import storage\n"))
    return source / "ports/ffmpeg/bmp/encode.vive"
