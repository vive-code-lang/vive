"""Both callable C interfaces for histories with word outputs."""
import ctypes as c
import os
from pathlib import Path
import subprocess

NUMERIC = Path(__file__).resolve().parent
CORE = NUMERIC.parents[2] / "core"
Word = c.c_uint64


def workers(work, source, names):
    exports = []
    for name in sorted(names):
        value = "vive_get_" + name
        exports.extend([name, "vive_" + name, name, value])
    options = [s for name in sorted(names) for s in ("--value-root", "vive_get_" + name)]
    subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", source, work, *exports, *options], check=True)
    library = work / "workers.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-fPIC", "-shared",
                    "-I", CORE / "runtime", *work.glob("*.c"), "-o", library], check=True)
    return c.CDLL(str(library))


def check_exports(test, lib, name, inputs, expected, width=1):
    class Reply(c.Structure):
        _fields_ = [("ok", c.c_bool), ("words", Word * width)]

    pointer, value = getattr(lib, "vive_" + name), getattr(lib, "vive_get_" + name)
    pointer.restype, value.restype = c.c_bool, Reply
    initial = [987654321 + i for i in range(width)]
    args = [c.c_bool(n) if isinstance(n, bool) else Word(int(n)) for n in inputs]
    out = [Word(n) for n in initial]
    ok = pointer(*args, *(c.byref(n) for n in out))
    reply = value(*args)
    words = [int(n) for n in expected]
    test.assertEqual((ok, [n.value for n in out]), (bool(words), words or initial))
    test.assertEqual((reply.ok, list(reply.words)), (bool(words), words or [0] * width))
