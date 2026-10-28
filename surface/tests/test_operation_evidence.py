"""A retained success label cannot replace actual duty-receiver observations."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.retire.evidence import validate

ROOT = Path(__file__).resolve().parents[2]


class OperationEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT/'docs/spec/results/surface-private-duty.json').read_text())

    def test_frozen_observations_and_command_receipts(self):
        validate(self.record)

    def test_missing_native_run_and_wrong_trap_sentinel_refuse(self):
        for mutation in ('missing', 'sentinel', 'fault'):
            record = deepcopy(self.record); run = record['runs']['generated']
            if mutation == 'missing': del run['observations']['actual-returned-gcc_O2']
            elif mutation == 'sentinel': run['observations']['actual-trapped-sanitized'][0]['observed']['words'][0] = 0
            else: run['observations']['actual-trapped-reference'][0]['fault'] = 'unexpected fault'
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate(record)

    def test_hidden_source_failure_weak_sanitizer_and_false_receipt_refuse(self):
        for mutation in ('source', 'sanitizer', 'receipt', 'dirty'):
            record = deepcopy(self.record); run = record['runs']['generated']
            if mutation == 'source': run['source_rejections'].pop()
            elif mutation == 'sanitizer':
                row = next(r for r in run['commands'] if r['label'] == 'actual-returned-sanitized-cc')
                row['argv'].remove('-fno-sanitize-recover=all')
            elif mutation == 'receipt':
                row = next(r for r in run['commands'] if r['label'] == 'actual-returned-clang_O0-0')
                row['stdout'] = '{"ok":true,"words":[1,0]}'
            else: run['working_changes'] = [' M surface/compiler/frontend.py']
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError): validate(record)

    def test_peer_refusal_and_allocator_observer_cannot_be_omitted(self):
        for mutation in ('result', 'allocator', 'private'):
            record = deepcopy(self.record); run = record['runs']['independent_peer']
            if mutation == 'result':
                next(r for r in run['commands'] if r['name']=='refusal-reference-0')['stdout']='{"status":"ok","result":73}'
            elif mutation == 'allocator':
                next(r for r in run['commands'] if r['name']=='clang-physical')['exit_code']=1
            else: run['rejected_boundaries'].remove('private-issuer')
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError): validate(record)


if __name__ == '__main__':
    unittest.main()
