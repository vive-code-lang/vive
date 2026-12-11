"""Replay integer source, scalar ABI, storage and proof checks."""
import ctypes as c
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
VIVE = CORE / '.lake/build/bin/vive'
NATIVE = CORE / '.lake/build/bin/nativeC'
SOURCE = HERE / 'kernels.vive'


def workers(root, source, *names):
    """Compile the selected entries together, in their requested order."""
    work = root / source.stem
    pairs = [arg for name in names for arg in (name, 'vive_' + name)]
    subprocess.run([NATIVE, 'export-many', source, work, *pairs], check=True)
    image = work / 'integers.so'
    subprocess.run([os.environ.get('CC', 'clang'), '-std=c11', '-O2', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', *work.glob('*.c'), '-o', image], check=True)
    lib = c.CDLL(str(image))
    return [getattr(lib, 'vive_' + name) for name in names]


if __name__ == '__main__':
    sys.path.insert(0, str(CORE.parent))
    from core.tests.run import run_clients, select

    sys.exit(run_clients(select(['core-source-forms'], [__file__], None)))
