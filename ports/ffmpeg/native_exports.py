"""Emit the port's procedure-named C files from checked Vive source modules."""
from itertools import chain
from pathlib import Path
import subprocess
import tempfile


def export_sources(native, out, groups, *, procedures=None, grants=(), cwd=None):
    procedures = procedures or {}
    out.mkdir(parents=True, exist_ok=True)
    generated = []
    with tempfile.TemporaryDirectory(dir=out) as temp:
        staging = Path(temp)
        for source, names in groups:
            pairs = [(name, "vive_" + name) for name in names]
            entries = ((procedures.get(name, name), symbol) for name, symbol in pairs)
            subprocess.run([native, "export-many", source, staging, *chain.from_iterable(entries), *grants],
                           cwd=cwd, check=True)
            for name, symbol in pairs:
                path = out / (name + ".c")
                (staging / (symbol + ".c")).replace(path)
                generated.append(path)
    return generated
