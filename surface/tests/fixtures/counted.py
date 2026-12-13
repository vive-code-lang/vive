"""Compile a group of counted-loop exports into one native observer library."""
from contextlib import contextmanager
import ctypes
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[3]
GROUP = ROOT / "surface/tests/count-iteration"


@contextmanager
def workers(client, cases):
    names = sorted({row["entry"] for row in cases})
    exports = [part for name in names for part in (name, "vive_" + name)]
    with TemporaryDirectory() as directory:
        out = Path(directory)
        subprocess.run([ROOT / "core/.lake/build/bin/nativeC", "export-many", client, out, *exports], check=True)
        library = out / "loops.so"
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-shared", "-fPIC",
                        "-I", ROOT / "core/runtime", *out.glob("*.c"), "-o", library], check=True)
        image = ctypes.CDLL(str(library))
        entries = {name: getattr(image, "vive_" + name) for name in names}
        for routine in entries.values():
            routine.restype = ctypes.c_bool
        yield entries
