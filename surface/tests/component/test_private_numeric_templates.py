"""Exercise generic and independently typed functions at their public boundaries."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

from surface.tests.numeric.exports import NUMERIC, check_exports, workers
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
                    check_exports(self, lib, name, row["inputs"], words)
                    formals = signatures[name]["parameters"]
                    inputs = [bool(value) if kind == "Bool" else value
                              for (_, kind), value in zip(formals, row["inputs"], strict=True)]
                    if path.parent == MATCH and not words:
                        with self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                            request("run", path=path, entry=name, inputs=inputs)
                    else:
                        result = {"status": "ok", "result": words[0]} if words else {"status": "trap"}
                        self.assertEqual(request("run", path=path, entry=name, inputs=inputs)["observation"], result)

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
            with self.assertRaisesRegex(Diagnostic, "S_ENTRY"):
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
