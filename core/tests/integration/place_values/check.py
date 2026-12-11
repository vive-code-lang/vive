"""Replay place value admission, execution and proof checks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
SOURCE = HERE / 'values.vive'
COPIES = HERE / 'copy_elements.vive'


if __name__ == '__main__':
    sys.path.insert(0, str(CORE.parent))
    from core.tests.run import run_clients, select

    sys.exit(run_clients(select(['core-linked-calls'], [__file__], None)))
