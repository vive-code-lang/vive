"""Retain actual generation observations after declared-result lowering."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate

RESULTS=Path(__file__).resolve().parents[2]/'docs/spec/results'


class OperationResultFrameEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record=json.loads((RESULTS/'surface-operation-result-frames.json').read_text())

    def test_full_width_results_match_the_independent_generation_receiver(self):
        validate(self.record,generation=True,planned=True,declared_results=True)
        control=json.loads((RESULTS/'surface-settlement-generation.json').read_text())
        self.assertEqual(self.record['observations'],control['observations'])

    def test_swapped_results_and_mislabeled_source_fail(self):
        for mutation in ('swapped','old-plan','public-source'):
            record=deepcopy(self.record)
            if mutation=='swapped':
                rows=record['observations']['baseline-reference']
                for row in rows:row['words'][0],row['words'][2]=row['words'][2],row['words'][0]
                next(c for c in record['commands'] if c['label']=='baseline-reference')['stdout']='\n'.join(map(json.dumps,rows))+'\n'
            else:
                record['source_kind']='internal nested-call generation plan' if mutation=='old-plan' else 'parsed Surface source'
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError):
                validate(record,generation=True,planned=True,declared_results=True)


if __name__=='__main__':unittest.main()
