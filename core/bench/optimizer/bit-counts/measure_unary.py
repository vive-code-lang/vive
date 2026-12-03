"""Compare the two standard-library readers using each compiler's own std."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
UNARY = HERE.parent / "word-narrow/unary"
sys.path.insert(0, str(HERE.parent / "literal-bytes/timing"))
from measure import main

if __name__ == "__main__":
    main(exports=(("bits_unary_bounded", "bit_reader.vive", "unary", 4),),
         modes=("short", "long", "truncated", "mixed"), controls=UNARY / "wordwise",
         adapter=UNARY / "read_unary.inc", clock_source=UNARY / "clock.c", per_core_std=True)
