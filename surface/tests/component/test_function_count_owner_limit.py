"""Count through a shared loan while the caller retains two vectors."""
from importlib import import_module
from pathlib import Path
import tempfile
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request

packet = import_module("surface.tests.iteration.function-count-owner-limit.check")


class FunctionCountOwnerLimit(unittest.TestCase):
    def test_both_count_helpers_preserve_public_values_and_relocated_calls(self):
        with tempfile.TemporaryDirectory() as tmp:
            unit = Path(tmp) / "unit.vive"
            for name in packet.FACTS["treatments"].values():
                source = packet.HERE / name
                exported = request("emit-core-export", path=source, entry="run", outputDir=tmp)
                unit.write_text(exported["core"])
                for row in packet.CASES:
                    if row["deny_allocation"] != -1:
                        continue
                    n, m, spare, check = row["inputs"]
                    words = row["expected"]["words"]
                    if words:
                        _, appended, left, right = words
                        value = {"tag": "Complete", "payload": [bool(appended), left, right]}
                        want = {"status": "ok", "result": value}
                    else:
                        want = {"status": "err", "result": None}
                    for path in (source, unit):
                        with self.subTest(source=name, row=row["id"], path=path.name):
                            result = request("run", path=path, entry="run", inputs=encode([n, m, spare, bool(check)]))
                            self.assertEqual(result["observation"], want)

    def test_count_body_can_hold_a_second_owner_beside_a_shared_loan(self):
        for source in ("count-one-owner-control", "count-two-owner-candidate"):
            path = packet.HERE / "fences" / (source + ".vive")
            body = path.read_text() + """
pub fn exercise(limit:Count):Count
  using original := bag.vector_init<word>(1)?
  return run(&original, limit)?
"""
            for limit in (0, 2):
                got = request("run", path=path, source=body, entry="exercise", inputs=[limit])
                self.assertEqual(got["observation"], {"status": "ok", "result": limit})

    def test_counting_does_not_discharge_a_taking_formal(self):
        path = packet.HERE / "candidate" / "bag.vive"
        source = path.read_text().replace("vec:&Vector", "take vec:Vector").replace("vector_len(vec)", "vector_len(&vec)")
        with self.assertRaisesRegex(Diagnostic, "'vec' must be vacant"):
            request("inspect", path=path, source=source)
