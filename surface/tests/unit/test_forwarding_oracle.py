"""Independent Result-forwarding expectation anchors."""
import unittest
from surface.tests.results.forwarding_oracle import KNOWN, corpus, expected


class ForwardingOracleContracts(unittest.TestCase):
    def test_literal_anchors(self):
        for entry, inputs, wanted in KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(expected(entry, inputs), wanted)

    def test_both_ordinary_variants_and_traps_are_distinct(self):
        cases = corpus()
        self.assertEqual(len(cases), 167)
        self.assertEqual({c['expected']['status'] for c in cases}, {'returned', 'trap'})
        self.assertEqual({c['expected']['words'][0] for c in cases
                          if c['expected']['status'] == 'returned'}, {0, 1})
        self.assertIn({'entry': 'two_inputs', 'inputs': [0, 11], 'expected': {'status': 'trap'}}, cases)


if __name__ == '__main__':
    unittest.main()
