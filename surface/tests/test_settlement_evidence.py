"""Actual generation values and failed allocation cannot disappear from evidence."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate

ROOT=Path(__file__).resolve().parents[2]


class SettlementEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.baseline=json.loads((ROOT/'docs/spec/results/surface-settlement-runtime.json').read_text())
        cls.generation=json.loads((ROOT/'docs/spec/results/surface-settlement-generation.json').read_text())

    def test_both_qualified_profiles_and_reconciliation(self):
        validate(self.baseline); validate(self.generation,generation=True)
        replay=json.loads((ROOT/'docs/spec/results/surface-settlement-reconciled.json').read_text())
        self.assertEqual(replay['base_records'],['surface-settlement-source.json','surface-settlement-runtime.json'])
        current=deepcopy(self.baseline)
        current.update(source_revision=replay['source_and_tools'],core_tools_built_from=replay['source_and_tools'])
        validate(current)
        with self.assertRaises(AssertionError): validate(self.generation)

    def test_consistently_forged_generation_still_fails_the_independent_oracle(self):
        record=deepcopy(self.generation)
        reference=record['observations']['baseline-reference']
        for row in reference:
            if row['inputs'][0]==7: row['words'][2]=1
        for cmd in record['commands']:
            if cmd['label']=='baseline-reference':
                cmd['stdout']='\n'.join(json.dumps(row) for row in reference)+'\n'
        with self.assertRaises(AssertionError): validate(record,generation=True)

    def test_missing_denial_weakened_sanitizer_and_wrong_source_claim_reject(self):
        for mutation in ('denial','sanitizer','source-claim','dirty-source','tool-pin'):
            record=deepcopy(self.generation)
            if mutation=='denial': record['observations']['baseline-sanitized'].pop()
            elif mutation=='sanitizer':
                next(c for c in record['commands'] if c['label']=='baseline-sanitized-cc')['argv'].remove('-fno-sanitize-recover=all')
            elif mutation=='source-claim': record['source_kind']='generated Surface nested call'
            elif mutation=='dirty-source': record['working_changes']=[' M source.vive']
            else: record['core_tools_built_from']='0'*40
            with self.subTest(mutation=mutation),self.assertRaises(AssertionError): validate(record,generation=True)


if __name__=='__main__': unittest.main()
