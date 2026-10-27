"""Known answers for the preimplementation structured-outcome corpus."""
import importlib.util
from pathlib import Path
import unittest

path = Path(__file__).parent / 'structured' / 'oracle.py'
spec = importlib.util.spec_from_file_location('structured_oracle', path)
oracle = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oracle)


class StructuredOracle(unittest.TestCase):
    def test_known_answers(self):
        for entry, inputs, expected in oracle.KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(oracle.expected(entry, inputs), expected)

    def test_unique_cases_and_transport_widths(self):
        cases = oracle.corpus()
        self.assertEqual(len(cases), 624)
        self.assertEqual(len({(c['entry'], tuple(c['inputs'])) for c in cases}), len(cases))
        for case in cases:
            if case['expected']['status'] == 'returned':
                self.assertEqual(len(case['expected']['words']), oracle.WIDTHS[case['entry']])

    def test_zero_errors_are_distinct_alternatives(self):
        self.assertEqual([oracle.expected('combine', [f, 0, 0])['words'] for f in range(4)],
                         [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0]])
