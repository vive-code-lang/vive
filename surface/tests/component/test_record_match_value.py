"""Compare typed and inferred record matches against the original effect traces."""
import json
import unittest

from surface.tests.fixtures.match_effects import EXAMPLES, TESTS, replay


class RecordMatches(unittest.TestCase):
    def replay(self, example):
        rows = json.loads((TESTS / example / "CASES.json").read_text())["rows"]
        replay(self, EXAMPLES / (example + ".vive"), rows)

    def test_typed_snapshot(self):
        self.replay("record-match-value")

    def test_inferred_snapshot(self):
        self.replay("match-result-inference")


if __name__ == "__main__":
    unittest.main()
