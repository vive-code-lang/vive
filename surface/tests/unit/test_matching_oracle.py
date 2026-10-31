import unittest
from surface.tests.results import matching_oracle as oracle


class MatchingOracle(unittest.TestCase):
    def test_literal_anchors(self):
        for entry, inputs, expected in oracle.KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(oracle.expected(entry, inputs), expected)

    def test_independent_corpora(self):
        cases = oracle.corpus()
        self.assertEqual(len(cases), 225)
        self.assertEqual(len({(c['entry'], tuple(c['inputs'])) for c in cases}), 225)
        scalar = oracle.scalar_corpus()
        self.assertEqual(len(scalar), 16)
        self.assertEqual(scalar[0]['expected'], {'status': 'ok', 'value': 3})
        self.assertEqual(scalar[10]['expected'], {'status': 'ok', 'value': 10})
        self.assertEqual(scalar[11]['expected'], {'status': 'trap'})
