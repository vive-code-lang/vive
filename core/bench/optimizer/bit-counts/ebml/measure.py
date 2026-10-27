"""Compare the unchanged Matroska integer-to-binary64 export with native casts."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "literal-bytes/timing"))
from measure import main

if __name__ == "__main__":
    main(exports=(("ebml_float_bits", "ebml.vive", "ebml", 5),),
         modes=("small", "wide", "ties", "mixed"), controls=HERE, clock_source=HERE / "clock.c")
