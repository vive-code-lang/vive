"""Replay the independent word deque histories, including allocation refusal."""
import json
from pathlib import Path
import unittest

from surface.tests.fixtures.core import collection_rows

STDLIB = Path(__file__).resolve().parents[1] / 'stdlib'


class StandardDeque(unittest.TestCase):
    def test_copied_reads_preserve_the_original_ring_histories(self):
        packet = STDLIB / 'deque'
        cases = json.loads((packet / 'CASES.json').read_text())['cases']
        rows = collection_rows(packet / 'lookup.vive', cases, entry='run')
        for case, row in zip(cases, rows, strict=True):
            with self.subTest(history=case['id']):
                self.assertEqual(row, case['reference_expected'])

    def test_wrapped_edits_preserve_order_and_release_all_storage(self):
        for name, counts in [
            ('reserve', (2,1,2,1,1,1)),
            ('edits', (1,1,2,1,1,1,1)),
            ('remainder', (1,1,1,1,1,1)),
        ]:
            packet = STDLIB / ('deque-' + name)
            cases = json.loads((packet / 'CASES.json').read_text())
            rows = collection_rows(packet / 'application.vive', cases, entry='run')
            for case, attempt, row in zip(cases, counts, rows, strict=True):
                with self.subTest(history=case['id']):
                    self.assertEqual(row, dict(status='returned', words=case['words'],
                                               allocation_attempts=attempt, elements_held=0, fault=None))


if __name__ == '__main__':
    unittest.main()
