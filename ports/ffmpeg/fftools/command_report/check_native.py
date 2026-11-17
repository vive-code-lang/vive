"""Compare FFmpeg's terminal and AVIO progress under identical clocks and stream counters."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native_fixture import compare_fixture


def check(stock, candidate):
    result = compare_fixture(stock, candidate, "ffmpeg", HERE / "report_fixture.c")
    oversized = next(line.decode() for line in result.splitlines() if line.startswith(b"oversized script bytes="))
    return {"oversized_progress": oversized, "human_reports": result.count(b" elapsed="), "scripts": result.count(b"progress="),
            "mappings": result.count(b"Stream mapping:"), "stdout_bytes": len(result)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    a = parser.parse_args()
    print(json.dumps(check(a.stock, a.candidate), indent=2))
