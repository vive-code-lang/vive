"""Run the framed procedure clients in parallel."""
from pathlib import Path
import sys


if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
    from core.tests.run import run_clients, select

    sys.exit(run_clients(select(['core-source-forms'], [__file__], None)))
