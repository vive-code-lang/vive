"""Missing strategies, wrong results and hidden stale-source evidence must fail."""
import copy
import json
from pathlib import Path
import unittest

from surface.tests.modules.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class ModuleEvidence(unittest.TestCase):
    def test_exact_corpus_observations_and_admitted_mutation(self):
        evidence = json.loads((ROOT/'docs/spec/results/surface-modules.json').read_text())
        validate(evidence)
        for change in ('result', 'trap', 'lane', 'duplicate', 'source', 'origin', 'refusal', 'control', 'api'):
            with self.subTest(change=change):
                edited = copy.deepcopy(evidence);run = edited['runs']['clang']
                if change == 'result':run['native']['inline-run-O2'][0]['observed']['words'][1] = 7
                elif change == 'trap':
                    row = next(r for r in run['native']['shared-narrowed-sanitized'] if r['observed']['status']=='trap')
                    row['observed']['words'] = [0,0]
                elif change == 'lane':run['native'].pop('shared-run-sanitized')
                elif change == 'duplicate':run['reference'][-1] = copy.deepcopy(run['reference'][0])
                elif change == 'source':run['source_state_start']['commit'] = '0'*40
                elif change == 'origin':run['rejections'][-1]['diagnostic']['source'] = 'entry.vive'
                elif change == 'refusal':run['rejections'].pop()
                elif change == 'control':run['controls'][0]['admitted'] = False
                else:run['controls'][0]['public_contract_unchanged'] = False
                with self.assertRaises(AssertionError):validate(edited)


if __name__ == '__main__':
    unittest.main()
