#!/usr/bin/env python3
from pathlib import Path
import sys

study = Path(__file__).resolve().parent
sys.path.insert(0, str(study.parents[2]))
from benchmarks.experiments import replay

if __name__ == "__main__":
    replay(study)
