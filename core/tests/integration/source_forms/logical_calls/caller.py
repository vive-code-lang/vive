"""Compile a logical caller and inspect its native results or source correspondence."""
import ctypes as c
from itertools import count
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parents[1]
CORE = HERE.parents[2]
SOURCE = HERE / "logical_calls.vive"
NATIVE = CORE / ".lake/build/bin/nativeC"
VIVE = CORE / ".lake/build/bin/vive"
SURFACE = CORE / ".lake/build/bin/surfaceCompiler"
WORD = c.c_uint64
OUT = c.POINTER(WORD)
BYTE = c.POINTER(c.c_uint8)


class Caller(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.source = self.work / "caller.vive"
        self.libraries = count()

    def saved(self, text):
        original = self.work / "original.vive"
        original.write_text(text)
        saved = self.work / "saved.vive"
        subprocess.run([SURFACE, "emit-core-export", original, "--entry", "caller",
                        "--export-name", "caller", "-o", saved], check=True)
        return saved.read_text()

    def export(self, text, inputs, *options, outputs=3):
        self.source.write_text(text)
        unit = self.work / "caller.c"
        with unit.open("wb") as out:
            subprocess.run([NATIVE, "export", self.source, "caller", "vive_caller", *options], stdout=out, check=True)
        # dlopen can reuse a loaded library if we compile another variant to its path.
        lib = self.work / f"caller-{next(self.libraries)}.so"
        subprocess.run([os.getenv("CC", "cc"), "-O2", "-shared", "-fPIC", "-I", CORE / "runtime",
                        unit, "-o", lib], check=True)
        fn = c.CDLL(str(lib)).vive_caller
        fn.argtypes = inputs + [OUT] * outputs
        fn.restype = c.c_bool
        return fn

    def assert_rejected(self, command, *diagnostics):
        result = subprocess.run(command, text=True, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        for message in diagnostics:
            self.assertIn(message, result.stderr)

    def check_framed(self, *also):
        return self.check_proofs("sourceFramed", *also)

    def check_proofs(self, *families, worker="caller"):
        result = subprocess.check_output([VIVE, "coverage", self.source, worker])
        proofs = json.loads(result)["exports"][0]["proofs"]
        for family in families:
            proof = proofs[family]
            assert proof["status"] == "proved", proof["firstUnsupported"]
        return proofs["sourceProgram"]["workers"]


def observe(fn, *inputs):
    values = [WORD(999) for _ in range(len(fn.argtypes) - len(inputs))]
    assert fn(*inputs, *(c.byref(v) for v in values))
    return tuple(v.value for v in values)
