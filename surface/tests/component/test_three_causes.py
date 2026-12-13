"""A wide copyable outcome can preserve each nominal cause, including zero."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.fixtures.word_observers import CORE, check_words, run
from surface.tests.three_cause_cases import CLIENT, SOURCE, cases, changes
from surface.tools.native_frontend import Diagnostic, request


class ThreeCauses(unittest.TestCase):
    def test_all_combinations_snapshots_and_scalar_projection(self):
        check_words(CLIENT, cases())
        with tempfile.TemporaryDirectory() as directory:
            for client, rows in changes(Path(directory)):
                check_words(client, rows)

    def test_three_equal_ranges_still_name_distinct_roles(self):
        descriptions = json.loads(run(CORE / ".lake/build/bin/declarations", "--within", SOURCE))
        report = next(n for n in descriptions["nominals"] if n["name"] == "Report")
        all_causes = next(a for a in report["alternatives"] if a["name"] == "All")
        self.assertEqual([ty["name"] for ty in all_causes["payload"]], ["Op", "First", "Second"])

    def test_the_third_cause_is_checked_at_construction_and_selection(self):
        source = SOURCE.read_text()
        for old, new, reason in [
            ("return All(op, a, b)", "return All(op, a, a)", "expects Second"),
            ("return All(op, a, b)", "return All(op, a)", "expects 3 fields"),
            ("All(_, _, b) =>", "All(_, b) =>", "binding for each field"),
            ("All(_, _, b) =>", "All(_, b, b) =>", "duplicate local"),
            ("All(0, 1, Second(value))", "All(0, 1, 4)", "outside range"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(Diagnostic, reason):
                request("check", path=SOURCE, source=source.replace(old, new))


if __name__ == "__main__":
    unittest.main()
