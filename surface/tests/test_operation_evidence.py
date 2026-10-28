"""A retained success label cannot replace actual duty-receiver observations."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.retire.evidence import validate, expand_reconciliation, validate_zero_holdout

ROOT = Path(__file__).resolve().parents[2]


class OperationEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((ROOT/'docs/spec/results/surface-private-duty.json').read_text())

    def test_frozen_observations_and_command_receipts(self):
        validate(self.record)

    def test_independent_zero_neighbor_and_original_trap_stay_distinct(self):
        record = json.loads((ROOT/'docs/spec/results/surface-private-duty-zero.json').read_text())
        validate_zero_holdout(record)
        for mutation in ('zero-fails', 'one-succeeds', 'missing-native', 'wrong-source'):
            altered = deepcopy(record)
            if mutation == 'zero-fails':
                altered['observations']['actual-zero-step-clang_O0'][0]['observed']['ok'] = False
            elif mutation == 'one-succeeds':
                altered['observations']['actual-trapped-reference'][0]['ok'] = True
            elif mutation == 'missing-native':
                altered['commands'].pop()
            else:
                row = next(r for r in altered['commands'] if r['label'] == 'actual-zero-step-surface')
                row['argv'] = [s.replace('candidate-zero.vive', 'candidate-trap.vive') for s in row['argv']]
            with self.subTest(mutation=mutation), self.assertRaises((AssertionError, KeyError)):
                validate_zero_holdout(altered)

    def test_reconciled_replay_preserves_receipts_and_requires_coherent_pins(self):
        delta = json.loads((ROOT/'docs/spec/results/surface-private-duty-reconciled.json').read_text())
        expanded = expand_reconciliation(self.record, delta)
        self.assertEqual(expanded['implementation_revision'], delta['qualification_revision'])
        for name in ('generated', 'independent_peer'):
            self.assertEqual(expanded['runs'][name]['commands'], self.record['runs'][name]['commands'])
        self.assertEqual(self.record['implementation_revision'], delta['source_unchanged_from'])
        for mutation in ('missing', 'wrong-pin', 'wrong-base', 'observation', 'receipt'):
            altered = deepcopy(delta); baseline = deepcopy(self.record)
            if mutation == 'missing': altered['replacements'].pop()
            elif mutation == 'wrong-pin': altered['replacements'][0]['value'] = '0'*40
            elif mutation == 'wrong-base': altered['source_unchanged_from'] = '0'*40
            elif mutation == 'observation': altered['replacements'][0]['path'] = ['status']
            else: baseline['runs']['generated']['commands'][0]['exit_code'] = 1
            with self.subTest(mutation=mutation), self.assertRaises(AssertionError):
                expand_reconciliation(baseline, altered)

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
