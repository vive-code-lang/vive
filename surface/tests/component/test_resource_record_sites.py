"""Replay physical close order and refusal values for the checked match programs."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.lease_histories import BIN, EXAMPLES, RESOURCES, observe_leases


class ResourceRecordSites(unittest.TestCase):
    def replay(self, packet, example, entries, first="Flow"):
        rows = json.loads((RESOURCES / packet / "CASES.json").read_text())["rows"]
        source = (EXAMPLES / (example + ".vive")).read_text()
        for row, native, reference in observe_leases(source, entries, (first, "Gate"), rows):
            with self.subTest(case=row["id"]):
                self.assertEqual(native, row["native"])
                expected = row["reference"]
                self.assertEqual(reference, {
                    "status": "ok" if expected["ok"] else "err",
                    "result": expected["words"] or None,
                })

    def test_settled_lease_cannot_be_consumed_again(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "both.vive"
            source.write_text("""resource Lease number:word
fn finish(take owner:Lease)
  unpack owner number

pub fn both()
  held := Lease(1)
  finish(move held)?
  finish(move held)?
""")
            result = subprocess.run([BIN / "vive", "check", source], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)
            self.assertIn("'held' is not definitely live", result.stderr)

    def test_matched_record_is_a_snapshot_until_close(self):
        self.replay("record-match-sites", "resource-record-site", ["run", "run"], "Gate")

    def test_refusal_closes_only_outstanding_owners(self):
        self.replay("ordinary-duty-matches", "ordinary-duty-matches", ["run2", "run3"])

    def test_cleanup_errors_keep_or_replace_the_selected_error(self):
        self.replay("scoped-duty-matches", "scoped-duty-matches", ["run_keep", "run_replace"])


if __name__ == "__main__":
    unittest.main()
