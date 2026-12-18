"""Compare branch and value lowering against the original operation histories."""
import json
from pathlib import Path
import unittest

from surface.tools.native_frontend import Diagnostic, request

HERE = Path(__file__).resolve().parents[1] / "control-flow/direct-conditions"
SOURCE = HERE / "typed.vive"
OPS = {"equal": "eq a b", "unequal": "eq a b", "less": "lt a b",
       "at_most": "le a b", "greater": "lt b a", "at_least": "le b a"}


class DirectConditions(unittest.TestCase):
    def test_comparison_edges_and_stored_value(self):
        words = SOURCE.read_text().replace("a b:N):bool", "a b:word):bool")
        *branches, stored = request("export-group", path=SOURCE, source=words,
                                    entries=[*OPS, "stored"])["entries"]
        for row, (entry, op) in zip(branches, OPS.items(), strict=True):
            with self.subTest(entry=entry):
                body = row["core"].split(f"pub fn {entry}(", 1)[1].split("\npub fn ", 1)[0]
                edges = [line.strip().split(" -> ")[0] for line in body.splitlines() if " -> " in line]
                self.assertEqual(edges, [op])
        self.assertRegex(stored["core"], r"(?m)^  select\.lt \w+ a b 1 0$")

    def test_comparisons_loops_and_effects(self):
        for row in json.loads((HERE / "CASES.json").read_text())["normal"]:
            with self.subTest(case=row["id"]):
                entry = row["entry"]
                args = [bool(row["inputs"][0])] if entry == "decide" else row["inputs"]
                inputs = ["hex:" + bytes(row["bytes"]).hex(), *args]
                if row["id"] == "walk-entry-trap":
                    with self.assertRaises(Diagnostic) as caught:
                        request("run", path=str(SOURCE), entry=entry, inputs=inputs)
                    self.assertEqual(caught.exception.code, "S_INPUT")
                    continue
                expected = row["expected"]
                words = expected["words"]
                if not expected["ok"]:
                    result = None
                elif entry == "decide":
                    result = {"tag": "Err" if words[0] else "Ok", "payload": words[1:]}
                else:
                    result = bool(words[0]) if entry in OPS else words[0]
                actual = request("run", path=str(SOURCE), entry=entry, inputs=inputs)["observation"]
                self.assertEqual(actual, {
                    "status": "ok" if expected["ok"] else "err",
                    "result": result, "mutableBytes": [row["final_bytes"]],
                })


if __name__ == "__main__":
    unittest.main()
