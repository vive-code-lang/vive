"""Compare private packet ownership, AVIO sizing, debug clocks and mux reports against FFmpeg."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from native_fixture import compare_fixture


def check(stock, candidate):
    observations = compare_fixture(stock, candidate, "ffmpeg_mux", HERE / "packet_fixture.c")
    return {"packet_writes": sum(line.startswith(b"result ") for line in observations.splitlines()), "thread_open": observations.count(b"thread "),
            "latency_reports": observations.count(b"muxer <-"), "final_reports": observations.count(b"muxing overhead:"),
            "matched_bytes": len(observations)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path)
    parser.add_argument("candidate_build", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock_build, args.candidate_build), indent=2))
