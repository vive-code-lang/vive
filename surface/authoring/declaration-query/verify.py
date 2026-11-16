"""Replay the public declaration CLI comparison at its published implementation."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import replay


if __name__ == '__main__':
    raise SystemExit(replay(__file__, '818170aece1b0fdfb3fc198982c45ba3048ecc70'))
