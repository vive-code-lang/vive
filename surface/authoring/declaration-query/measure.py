"""Replay the measured declaration workflow with its original compiler and observer."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from replay import replay


if __name__ == '__main__':
    raise SystemExit(replay(__file__, '044b8d1cf369d996bccd6274636361536b966218'))
