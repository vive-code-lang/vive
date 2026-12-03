"""Time the unchanged bounded unary reader and checked Rust/C++ implementations."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "literal-bytes/timing"))
from measure import main


if __name__ == "__main__":
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--controls", choices=("scalar", "wordwise"), default="wordwise")
    args, remaining = parser.parse_known_args()
    sys.argv[1:] = remaining
    main(exports=(("bits_unary_bounded", "bit_reader.vive", "unary", 4),),
         modes=("short", "long", "truncated", "mixed"),
         controls=HERE if args.controls == "scalar" else HERE / "wordwise",
         adapter=HERE / "read_unary.inc", clock_source=HERE / "clock.c")
