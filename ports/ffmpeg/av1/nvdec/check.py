"""Compare the checked and reference NVDEC submissions without a device."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from av1.nvdec.build import library
from av1.hardware_check import main

if __name__ == "__main__":
    main(HERE, library)
