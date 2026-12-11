"""Replay all IEEE clients against the built Core executables."""
from pathlib import Path
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
    from core.tests.run import run_clients, select

    sys.exit(run_clients(select(['core-loop-integration'], [__file__], None)))
