"""Instantiate the same ring operation for words and a nondisposable owner."""
from pathlib import Path
import os

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]

def make(directory, kind):
    template = (HERE/'trace.vive.in').read_text()
    source = template.replace('@CLIENT@', (HERE/(kind+'.vive.inc')).read_text())
    source = source.replace('@T@', 'word' if kind=='word' else 'Resident')
    output = directory/'trace.vive'
    output.write_text(source.replace('@LIB@', os.path.relpath(CORE/'std/owned_deque.vive',directory)))
    return output
