"""Literal anchors for the independent returned-outcome corpus."""
import unittest
from surface.tests.results.oracle import KNOWN, corpus, expected


class ResultOracleContracts(unittest.TestCase):
    def test_literal_outcomes(self):
        for entry, inputs, answer in KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(expected(entry, inputs), answer)

    def test_distinct_false_error_and_trap(self):
        self.assertEqual(expected('bool_input', [1]), {'status': 'returned', 'words': [0, 0]})
        self.assertEqual(expected('bool_input', [0]), {'status': 'returned', 'words': [1, 0]})
        self.assertEqual(expected('bool_input', [2]), {'status': 'trap'})
        self.assertEqual(len(corpus()), 131)


if __name__ == '__main__':
    unittest.main()
