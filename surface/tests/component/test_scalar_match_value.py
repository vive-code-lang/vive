"""Scalar joins, scoped payloads and ordered effects in both selected arms."""
from ctypes import c_uint64 as Word
import json
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.scalar_cases import Probe, check_probes
from surface.tests.fixtures.match_effects import EXAMPLES, TESTS, replay
from surface.tools.native_frontend import Diagnostic, request

HERE = TESTS / "scalar-match-value"
SOURCE = EXAMPLES / "scalar-match-value.vive"
ARM = "    Ok(value) => value"


class ScalarMatchValue(unittest.TestCase):
    def test_no_default_is_needed_for_a_positive_result(self):
        rows = json.loads((HERE / "CASES.json").read_text())["rows"]
        cases = [(*row["inputs"], row["expected"]["words"][0] if row["expected"]["ok"] else None)
                 for row in rows]
        probes = [Probe("run", [Word, Word], Word, cases),
                  Probe("truth", [Word], Word, [(1, 0), (2, 1)])]
        check_probes(SOURCE, probes)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "block.vive"
            path.write_text(SOURCE.read_text().replace(ARM, "    Ok(value) =>\n      next := value\n      yield next"))
            check_probes(path, probes)

    def test_only_one_arm_runs_and_refusal_skips_the_continuation(self):
        rows = json.loads((HERE / "effects/CASES.json").read_text())["rows"]
        replay(self, HERE / "effects/selected.vive", [
            dict(row, entry=entry, reference=row["expected"]) for entry in ("run", "control") for row in rows])

    def test_unselected_arms_still_obey_nominal_type_and_scope(self):
        source = "domain Other = 2..=9\n" + SOURCE.read_text()
        for before, after, message in [
            ("picked:Positive", "picked:Other", "result expects Other"),
            (ARM, "", "missing Reply arm 'Ok'"),
            (ARM, ARM + "\n    Ok(other) => other", "duplicate Reply arm 'Ok'"),
            (ARM, "    Ok(x,y) => x", "binding for each field"),
            ("Err => Positive(2 / (1 - word(mode)))", "Err => 1", "outside range"),
            ("return Out(picked)", "return Out(value)", "unknown place 'value'"),
            (ARM, "    Ok(value) =>\n      next := value", "must yield"),
            (ARM, "    Ok(value) => return value", "result expects Out"),
        ]:
            with self.subTest(arm=after), self.assertRaisesRegex(Diagnostic, message):
                request("check", path=SOURCE, source=source.replace(before, after))


if __name__ == "__main__":
    unittest.main()
