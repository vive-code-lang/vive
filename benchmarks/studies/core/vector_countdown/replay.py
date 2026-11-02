"""Measure the retained countdown compiler on unchanged owning vector workloads."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from benchmarks.studies.stdlib.vector_direct_edits.replay import main

if __name__ == "__main__":
    main(evidence=HERE, treatment="candidate", environment="VIVE_VECTOR_COUNTDOWN",
         product_name="vector-countdown", description=__doc__)
