"""Incomplete or corrupted qualification records must fail independently."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.public_outcome_evidence import validate

PATH = Path(__file__).resolve().parents[2]/'docs/spec/results/surface-public-outcomes.json'


class PublicOutcomeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.evidence=json.loads(PATH.read_text())

    def test_retained_record(self):
        self.assertEqual(validate(self.evidence)['native_per_compiler'],546)

    def test_lost_coverage_or_altered_values_refuse(self):
        mutations=[
            lambda r:r['runs']['clang']['runs'].pop(),
            lambda r:r['runs']['gcc']['promotions'].pop(),
            lambda r:r['runs']['clang']['runs'][0]['native']['O2'][0].update(words=[0,1,0,0]),
            lambda r:r['runs']['gcc']['source_state_start'].update(commit='stale'),
            lambda r:r['runs']['clang']['apis']['read']['domains'].update({'contracts.E':[0,4]}),
            lambda r:r['runs']['gcc']['controls'][0].update(detected=False),
            lambda r:next(c for c in r['runs']['clang']['commands']
                          if c['label'].endswith('-sanitized')).update(stderr_bytes=1),
            lambda r:r['initial_attempts']['gcc'].update(status='passed'),
        ]
        for index,mutate in enumerate(mutations):
            with self.subTest(index=index):
                record=copy.deepcopy(self.evidence); mutate(record)
                with self.assertRaises(ValueError): validate(record)


if __name__=='__main__': unittest.main()
