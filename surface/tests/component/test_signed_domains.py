"""Replay the independent signed inputs through Reference and both native interfaces."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tools.native_frontend import Diagnostic, request

TESTS = Path(__file__).resolve().parents[1]
CORE = TESTS.parents[1] / "core"
SIGNED = TESTS / "numeric/signed"
Word = c.c_uint64


def workers(work, source, names):
    exports = []
    for name in sorted(names):
        value = "vive_get_" + name
        exports.extend([name, "vive_" + name, name, value])
    options = [s for name in sorted(names) for s in ("--value-root", "vive_get_" + name)]
    subprocess.run([CORE / ".lake/build/bin/nativeC", "export-many", source, work, *exports, *options], check=True)
    library = work / "signed.so"
    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-fPIC", "-shared",
                    "-I", CORE / "runtime", *work.glob("*.c"), "-o", library], check=True)
    return c.CDLL(str(library))


class Reply(c.Structure):
    _fields_ = [("ok", c.c_bool), ("payload", Word)]


class SignedDomains(unittest.TestCase):
    def test_scalar_histories(self):
        for group in ("", "bits", "counts", "divmod", "product", "shifts"):
            packet = json.loads((SIGNED / group / "CASES.json").read_text())
            rows = packet["cases"]
            source = SIGNED / group / packet["source"]
            with tempfile.TemporaryDirectory() as temp:
                lib = workers(Path(temp), source, {row["entry"] for row in rows})
                for row in rows:
                    name, expected = row["entry"], row["expected"]
                    with self.subTest(case=row["id"]):
                        n = expected["semantic_value"]
                        result = request("run", path=source, entry=name, inputs=row["semantic_inputs"])["observation"]
                        self.assertEqual((result["status"], result["result"]), ("err" if n is None else "ok", n))
                        args = [Word(int(word)) for word in row["physical_inputs"]]
                        pointer, value = getattr(lib, "vive_" + name), getattr(lib, "vive_get_" + name)
                        pointer.restype, value.restype = c.c_bool, Reply
                        out = Word(987654321)
                        ok = pointer(*args, c.byref(out))
                        reply = value(*args)
                        if n is None:
                            self.assertEqual((ok, out.value, reply.ok, reply.payload), (False, 987654321, False, 0))
                        else:
                            word, = map(int, expected["physical_words"])
                            self.assertEqual((ok, out.value, reply.ok, reply.payload), (True, word, True, word))

    def test_invalid_wire_inputs(self):
        packet = json.loads((SIGNED / "NEGATIVES.json").read_text())
        for row in packet["cli_wire_refusals"]:
            with self.subTest(case=row["id"]), self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                request("run", path=SIGNED / "source.vive", entry=row["entry"],
                        inputs=json.loads(row["input_json_text"]))

    def test_unsigned_maximum_is_not_a_signed_mask(self):
        for expression in ("x + word.max", "word.max * x", "x ^ word.max"):
            source = "pub domain I = i64\npub fn f(x:I):I => " + expression
            with self.subTest(expression=expression), self.assertRaisesRegex(Diagnostic, "outside i64"):
                request("check", path="<source>", source=source)

    def test_constant_failures_keep_their_checks(self):
        for expression in ("1 / 0", "1 % 0", "0 >> I(-1)", "(1 << 63) >> 1", "(i64.min * -1) * 0"):
            source = "pub domain I = i64\npub fn f():I => " + expression
            with self.subTest(expression=expression):
                row = request("run", path="<source>", source=source, entry="f", inputs=[])["observation"]
                self.assertEqual(row["status"], "err")
