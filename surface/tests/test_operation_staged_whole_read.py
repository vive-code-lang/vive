"""Staged callers preserve the original distinct resource outcomes."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.whole_read.staged.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class StagedWholeRead(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.core = json.loads((ROOT / 'docs/research/results/staged-whole-read-core.json').read_text())
        cls.surface = json.loads((ROOT / 'docs/research/results/staged-whole-read-surface-units.json').read_text())

    def test_separate_source_pins_match_all_independent_observations(self):
        validate(self.core); validate(self.surface, surface_units=True)
        self.assertEqual(self.core['observations'], self.surface['observations'])
        self.assertNotEqual(self.core['source_revision'], self.surface['source_revision'])

    def test_original_four_holdouts_remain_the_expectation(self):
        directory = ROOT / 'surface/tests/operations/whole_read'
        original = json.loads((directory / 'cases.json').read_text())['required_outcomes']
        staged = json.loads((directory / 'staged/cases.json').read_text())
        self.assertEqual([c['id'] for c in staged['cases'][:4]], [c['id'] for c in original])
        for new, old in zip(staged['cases'], original):
            self.assertEqual(new['inputs'], [old[k] for k in ('generation', 'target_generation', 'ack_generation')])
            self.assertEqual(new['words'][1], old['backing_words'][0])
        self.assertEqual(staged['cases'][2]['words'][2], original[2]['next_generation'])

    def test_missing_denial_or_substituted_source_route_rejects(self):
        for kind in ('no-denial', 'internal-emission', 'false-whole-surface', 'wrong-duty'):
            record = deepcopy(self.surface)
            if kind == 'no-denial': record['observations']['baseline-sanitized'].pop()
            elif kind == 'internal-emission':
                next(c for c in record['commands'] if c['label'] == 'baseline-target-surface-emit')['argv'][0] = 'probe'
            elif kind == 'false-whole-surface': record['surface_client'] = True
            else:
                command = next(c for c in record['commands'] if c['label'] == 'baseline-ack-surface-context')
                reply = json.loads(command['stdout'])
                reply['functions']['finish_ack']['roles'][1]['anchor'] = 'other'
                command['stdout'] = json.dumps(reply)
            with self.subTest(kind=kind), self.assertRaises(AssertionError):
                validate(record, surface_units=True)


if __name__ == '__main__':
    unittest.main()
