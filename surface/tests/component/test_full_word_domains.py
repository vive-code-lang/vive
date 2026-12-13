"""Independent word arithmetic, conversion and loop cases through Reference and native C."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.numeric.exports import NUMERIC, check_exports, workers
from surface.tools.native_frontend import Diagnostic, request


def cases(group, packet="CASES"):
    return json.loads((NUMERIC / group / (packet + ".json")).read_text())


class WordDomains(unittest.TestCase):
    def replay(self, source, rows):
        with tempfile.TemporaryDirectory() as temp:
            lib = workers(Path(temp), source, {row.get("entry", "run") for row in rows})
            for row in rows:
                with self.subTest(case=row["id"]):
                    name = row.get("entry", "run")
                    expected = row["expected"]
                    if "words" in expected:
                        words = expected["words"]
                        result = words[0] if words else None
                    else:
                        result = expected.get("value")
                        words = row.get("expected_words", [] if result is None else [result])
                    check_exports(self, lib, name, row["inputs"], words)
                    actual = request("run", path=source, entry=name, inputs=row["inputs"])["observation"]
                    reply = {"status": "trap"} if result is None else {"status": "ok", "result": result}
                    self.assertEqual(json.dumps(actual, sort_keys=True), json.dumps(reply, sort_keys=True))

    def test_scalar_histories(self):
        for group in ("bitwise", "division", "full-word", "shifts"):
            self.replay(NUMERIC / group / "candidate.vive", cases(group)["behaviors"])
        self.replay(NUMERIC / "contextual-literals/candidate.vive", cases("contextual-literals")["cases"])
        self.replay(NUMERIC / "conversion-operands/source.vive", cases("conversion-operands")["rows"])
        self.replay(NUMERIC / "full-word/narrow-control.vive", cases("full-word", "NARROW")["rows"])

    def test_loop_histories(self):
        root = "division/loop-composition"
        rows = cases(root)["cases"]
        for source in sorted({row["source"] for row in rows}):
            self.replay(NUMERIC / root / source, [r for r in rows if r["source"] == source])

    def test_wire_integers(self):
        source = NUMERIC / "full-word/candidate.vive"
        for row in cases("full-word")["cli_identity"]:
            with self.subTest(case=row["id"]):
                args = dict(path=source, entry="identity", inputs=json.loads(row["inputs_json"]))
                if "diagnostic" in row["expected"]:
                    with self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                        request("run", **args)
                else:
                    reply = request("run", **args)["observation"]
                    self.assertEqual(reply, {"status": "ok", "result": row["expected"]["value"]})

    def test_masks_preserve_operand_checks_and_widths(self):
        source = """pub domain K = 1..=127
pub fn restricted(k:K):word => 8 >> K(word(k) & 63)
pub fn checked(x:u8, k:word):u8 => x >> (k & 63)
pub fn masked(x:i8, k:word):i8 => x >>% k
pub fn negate(x y:i8):i8 => -x +% y
pub fn update(val x:u8):u8
  x |= 1
  return x + 1
"""
        for name, inputs, result in (
            ("restricted", [64], None), ("restricted", [65], 4),
            ("checked", [128, 71], 1), ("checked", [0, 8], None),
            ("masked", [-128, 9], -64), ("negate", [-128, 1], None),
            ("update", [252], 254), ("update", [254], None),
        ):
            with self.subTest(entry=name, inputs=inputs):
                out = request("run", path="<source>", source=source, entry=name, inputs=inputs)["observation"]
                self.assertEqual((out["status"], out["result"]), ("err" if result is None else "ok", result))
