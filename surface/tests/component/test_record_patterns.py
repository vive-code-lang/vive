"""Match copyable record payloads and retain their nominal identity and local scope."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.component.test_record_bindings import RECORDS, replay, run
from surface.tools.native_frontend import Diagnostic, request

PATTERNS = RECORDS / "patterns"


class RecordPatterns(unittest.TestCase):
    def test_selected_and_immediate_matches_keep_payload_snapshots(self):
        replay(self, PATTERNS)

    def test_mismatch_can_break_or_continue_and_discards_remain_checked(self):
        for entry in ("run", "continue_control"):
            for flag, value in [(False, 50), (True, 8)]:
                self.assertEqual(run(PATTERNS / "loop-exits.vive", [7, flag], entry)["result"], value)
        for entry, value in [("run", 1), ("scalar_discards", 7)]:
            self.assertEqual(run(PATTERNS / "discards.vive", [7, True], entry)["result"], value)
            self.assertEqual(run(PATTERNS / "discards.vive", [18, True], entry)["status"], "err")

    def test_result_api_keeps_equal_bounds_on_distinct_payload_domains(self):
        for entry, domain in [("failure", "At"), ("reply", "Mark")]:
            api = request("api", path=PATTERNS / "replies.vive", entry=entry)
            bounds = {name: item["bounds"] for name, item in api["domains"].items()}
            self.assertEqual(bounds, {"Wide": [0, 255], "Count": [0, 17], "Code": [0, 0], domain: [0, 3]})

    def test_pattern_payload_anchors_generic_input_type(self):
        for source in ("explicit.vive", "inferred.vive"):
            path = PATTERNS / "informed-inference" / source
            self.assertEqual(run(path, [7, True])["result"], 8)
            self.assertEqual(run(path, [18, True])["status"], "err")
            self.assertEqual(run(path, [18, False])["result"], 50)

    def test_scalar_and_record_payloads_can_cross_a_consuming_cleanup(self):
        with tempfile.TemporaryDirectory() as tmp:
            for name in ("scalar-unrelated-record", "record-payload-in-using"):
                source = PATTERNS / "informed-using" / (name + ".vive")
                lowered = request("emit-core-export", path=str(source), entry="run", outputDir=tmp)
                path = Path(tmp) / "checked.vive"
                path.write_text(lowered["core"])
                request("check", path=str(path))

    def test_arity_scope_payload_identity_and_exhaustiveness(self):
        source = PATTERNS / "named-match.vive"
        text = source.read_text()
        for old, new, reason in [
            ("Produced(prefix, row, tail)", "Produced(row, row, tail)", "duplicate local"),
            ("Produced(prefix, row, tail)", "Produced(row, tail)", "binding for each field"),
            ("Refused(_) => return 100", "Refused(_) => return Wide(row.left)", r"unknown place 'row\.left'"),
            ("reply(n, flag)?", "reply(row, flag)?", "unknown place 'row'"),
            ("row = Left(0, false)", "row = Right(0, false)", "expected Right, found Left"),
            ("      Refused(_) => return 100\n", "", "missing Reply arm 'Refused'"),
        ]:
            with self.subTest(edit=old), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=str(source), source=text.replace(old, new, 1))
