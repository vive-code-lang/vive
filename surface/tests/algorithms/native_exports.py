"""Build checked Core exports for native client comparisons."""
import ctypes
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'


def run(command, cwd=ROOT):
    return subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, check=True).stdout


def pointer_export(program, entry, symbol, directory, cc):
    source = directory / 'worker.c'
    library = directory / 'worker.so'
    source.write_text(run([CORE / '.lake/build/bin/nativeC', 'export', program, entry, symbol]))
    run([cc, '-O2', '-shared', '-fPIC', '-I', CORE / 'runtime', source, '-o', library])
    return getattr(ctypes.CDLL(str(library)), symbol)
