"""Literal controls for the preimplementation Result-local behavior corpus."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).parent / 'results'))
import local_oracle as oracle


class ResultLocalOracle(unittest.TestCase):
    def test_known_answers(self):
        for entry, inputs, expected in oracle.KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(oracle.expected(entry, inputs), expected)

    def test_corpus_has_unique_inputs_and_complete_boundaries(self):
        cases = oracle.corpus()
        self.assertEqual(len(cases), 225)
        self.assertEqual(len({(c['entry'], tuple(c['inputs'])) for c in cases}), 225)
        for entry in oracle.ENTRIES[:-1]:
            self.assertEqual(oracle.expected(entry, [2**64 - 1]), {'status': 'trap'})

    def test_standalone_known_answers(self):
        cases = {c['inputs'][0]: c['expected'] for c in oracle.scalar_corpus()}
        self.assertEqual(cases[0], {'status': 'ok', 'value': 3})
        self.assertEqual(cases[10], {'status': 'ok', 'value': 10})
        self.assertEqual(cases[11], {'status': 'trap'})


if __name__ == '__main__':
    unittest.main()
