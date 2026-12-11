"""Replay object layout admission, execution and proof checks."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'packets.vive'
STORAGE = HERE / 'storage.vive'
GENERIC = HERE / 'generic.vive'


if __name__ == '__main__':
    sys.path.insert(0, str(CORE.parent))
    from core.tests.run import run_clients, select

    sys.exit(run_clients(select(['core-source-forms'], [__file__], None)))
