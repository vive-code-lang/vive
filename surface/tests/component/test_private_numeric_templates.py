"""Exercise generic and independently typed functions at their public boundaries."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.numeric.exports import CORE, NUMERIC, check_exports, workers
from surface.tools import context, edit
from surface.tools.native_frontend import Diagnostic, request

ROOT = NUMERIC.parent / "inference"
GENERIC = ROOT / "private-numeric-generics"
MATCH = ROOT / "numeric-template-matches"


def cases(folder):
    return json.loads((folder / "CASES.json").read_text())


class PrivateIntegers(unittest.TestCase):
    def replay(self, path, rows, signatures):
        with tempfile.TemporaryDirectory() as tmp:
            lib = workers(Path(tmp), path, {r["entry"] for r in rows})
            for row in rows:
                name, words = row["entry"], row["expected"]["words"]
                with self.subTest(source=path.name, entry=name, inputs=row["inputs"]):
                    formals = signatures[name]["parameters"]
                    inputs = [bool(value) if kind == "Bool" else value
                              for (_, kind), value in zip(formals, row["inputs"], strict=True)]
                    check_exports(self, lib, name, inputs, words)
                    if path.parent == MATCH and not words:
                        with self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                            request("run", path=path, entry=name, inputs=inputs)
                    else:
                        result = {"status": "ok", "result": words[0]} if words else {"status": "trap"}
                        self.assertEqual(request("run", path=path, entry=name, inputs=inputs)["observation"], result)

    def check_calls(self, path, rows):
        with tempfile.TemporaryDirectory() as directory:
            lib = workers(Path(directory), path, {entry for entry, _, _ in rows})
            for entry, n, value in rows:
                with self.subTest(entry=entry, n=n):
                    result = {"status": "err" if value is None else "ok", "result": value}
                    self.assertEqual(request("run", path=path, entry=entry, inputs=[n])["observation"], result)
                    check_exports(self, lib, entry, [n], [] if value is None else [value])

    def test_generic_value_parameter_can_change_its_private_copy(self):
        self.check_calls(GENERIC / "private-copy.vive", [("delta", 2, 1), ("delta", 3, None)])

    def test_repeated_scalar_reads_in_an_open_function(self):
        self.check_calls(GENERIC / "repeated-read.vive", [
            ("times_three", 3, 9), ("times_three", 4, None), ("difference", 8, 1), ("difference", 9, None),
        ])

    def test_specializations_and_concrete_controls(self):
        for folder in (GENERIC, GENERIC / "arithmetic", GENERIC / "auxiliary", MATCH):
            packet = cases(folder)
            rows = packet.get("rows") or packet["positive_literals"]
            control = "control.vive" if folder == MATCH else "concrete-control.vive"
            for name in ("candidate.vive", control):
                self.replay(folder / name, rows, packet["api_literal"]["functions"])

    def test_argument_types_remain_distinct(self):
        for name in ("mixed-actuals", "auxiliary/mixed-argument", "auxiliary/wrong-auxiliary",
                     "auxiliary/unknown-auxiliary"):
            with self.subTest(source=name), self.assertRaises(Diagnostic):
                request("check", path=GENERIC / (name + ".vive"))
        row = request("run", path=GENERIC / "auxiliary/nonscalar-auxiliary.vive", entry="entry", inputs=[111])
        self.assertEqual(row["observation"], {"status": "ok", "result": 111})

    def test_every_concrete_request_checks_the_body(self):
        path = GENERIC / "per-instance-literal.vive"
        text = path.read_text()
        source = text[:text.index("pub fn run_count")]
        row = request("run", path=path, source=source, entry="run_byte", inputs=[0, 1])
        self.assertEqual(row["observation"], {"status": "ok", "result": 255})
        with self.assertRaisesRegex(Diagnostic, "255.*outside"):
            request("check", path=path, source=text)

    def test_rejects_invalid_values_even_in_unselected_arms(self):
        path = MATCH / "candidate.vive"
        base = path.read_text()
        for value in ("Twin(2)", "1", "T(value)"):
            source = base.replace("Err(error) => picked = b", "Err(error) => picked = " + value)
            with self.subTest(value=value), self.assertRaises(Diagnostic):
                request("run", path=path, source=source, entry="run_value", inputs=[2, 7, 0])

    def test_one_checked_edit_updates_every_specialization(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "program.vive"
            shutil.copyfile(GENERIC / "candidate.vive", path)
            selected = context.inspect(path, "run_count", expand=["max"])
            body = selected["functions"]["max"]["body"]
            with self.assertRaisesRegex(Diagnostic, "S_VISIBILITY"):
                request("api", path=path, entry="max")
            with self.assertRaisesRegex(Diagnostic, "255.*outside"):
                edit.apply(path, "max", selected["revision"], "  return 255")
            revised = edit.apply(path, "max", selected["revision"], body.replace(" < ", " > "))
            self.replay(path, cases(GENERIC / "normal-tools")["min_positive_literals"],
                        cases(GENERIC)["api_literal"]["functions"])
            with self.assertRaises(edit.EditError) as stale:
                edit.apply(path, "max", selected["revision"], body)
            self.assertEqual(stale.exception.code, "E_STALE")
            edit.apply(path, "max", revised["revision"], body)
            result = request("run", path=path, entry="run_count", inputs=[0, 2])["observation"]
            self.assertEqual(result, {"status": "ok", "result": 2})

    def test_argument_effects_precede_the_call_once(self):
        folder = GENERIC / "effectful-actuals"
        trace = NUMERIC.parent / "modules/owning-call-arguments/trace"
        rows = cases(folder)["rows"]
        native = folder / "native.vive"
        replacement = ["--use-module", folder / "reference.vive", native]
        with tempfile.TemporaryDirectory() as tmp:
            worker, exe = Path(tmp) / "worker.c", Path(tmp) / "calls"
            for treatment in ("candidate", "concrete-control"):
                path = folder / (treatment + ".vive")
                for entry in sorted({row["entry"] for row in rows}):
                    command = [CORE / ".lake/build/bin/nativeC", "export", path, entry, "vive_actual_run", *replacement]
                    if treatment == "candidate" and entry == "run_single":
                        untrusted = subprocess.run(command, capture_output=True, text=True)
                        self.assertNotEqual(untrusted.returncode, 0)
                        self.assertIn("requires host trust", untrusted.stderr)
                    worker.write_bytes(subprocess.check_output([*command, "--trust-foreign-module", native]))
                    subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", CORE / "runtime",
                                    "-I", trace, worker, trace / "trace.c", folder / "host.c", "-o", exe], check=True)
                    for row in rows:
                        if row["entry"] != entry:
                            continue
                        with self.subTest(treatment=treatment, case=row["id"]):
                            words = row["expected"]["words"]
                            result = {"status": "ok", "result": words[0]} if words else {"status": "trap"}
                            actual = request("run", path=path, entry=entry, inputs=row["inputs"])["observation"]
                            self.assertEqual(actual, result)
                            recorded = row["native"]
                            expected = dict(recorded, raw_words=list(map(int, recorded["raw_words"])))
                            observed = json.loads(subprocess.check_output([exe, str(row["inputs"][0])]))
                            self.assertEqual(observed, expected)
