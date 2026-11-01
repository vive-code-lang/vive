"""Retained evidence must keep independent values, custody and tool receipts."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).parents[1]
spec = importlib.util.spec_from_file_location('collection_instance_evidence', HERE/'collections/direct/evidence.py')
evidence = importlib.util.module_from_spec(spec); spec.loader.exec_module(evidence)
REPORT = HERE.parents[1]/'docs/spec/results/surface-collection-instances.json'


class CollectionInstanceEvidence(unittest.TestCase):
    def records(self):
        return evidence.expand(json.loads(REPORT.read_text()))['qualified']

    def test_both_compilers_match_frozen_cases(self):
        records = self.records()
        self.assertEqual(set(records), {'clang', 'gcc'})
        for record in records.values(): evidence.validate(record)

    def test_current_core_replay_preserves_observations(self):
        current = evidence.expand(json.loads(REPORT.with_name(
            'surface-collection-instances-current.json').read_text()))['qualified']
        self.assertEqual(set(current), {'clang', 'gcc'})
        for cc, record in current.items():
            evidence.validate(record)
            for field in ('reference', 'native', 'controls'):
                self.assertEqual(record[field], self.records()[cc][field])
        core_spec = importlib.util.spec_from_file_location('vector_evidence', HERE/'collections/vector/evidence.py')
        core_evidence = importlib.util.module_from_spec(core_spec); core_spec.loader.exec_module(core_evidence)
        core = json.loads(REPORT.with_name('surface-collection-core-current.json').read_text())
        pin = 'da457d385908ce08b4ebfb28fe5a190e246f3007'
        core_evidence.validate_core(core, source=pin, tools=pin)

    def test_failed_source_checks_remain_failed(self):
        record = evidence.expand(json.loads(REPORT.with_name(
            'surface-collection-instances-current.json').read_text()))
        self.assertEqual(set(record['failed_source_checks']), {'clang', 'gcc'})
        for cc, failed in record['failed_source_checks'].items():
            self.assertEqual(failed['status'], 'failed')
            self.assertNotIn('source_state_end', failed)
            self.assertIn('AssertionError', failed['traceback'])
            for field in ('reference', 'native', 'controls'):
                self.assertEqual(failed[field], record['qualified'][cc][field])

    def test_missing_or_changed_observations_reject(self):
        for kind in ('value', 'allocation', 'leak', 'module', 'total'):
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                record = deepcopy(self.records()['clang'])
                if kind=='value': record['reference']['deque-inline'][0]['words'][1] = 66
                elif kind=='allocation': record['native']['vector-shared-O2'][1]['allocation_attempts'] = 0
                elif kind=='leak': record['native']['deque-shared-O0'][5]['live_blocks'] = 1
                elif kind=='module': record['native'].pop('modules-mirrored-inline-O2')
                else: record['native_count'] = 311
                evidence.validate(record)

    def test_weakened_controls_and_receipts_reject(self):
        for kind in ('refusal', 'admission', 'duplicate', 'sanitizer', 'observation', 'pin'):
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                record = deepcopy(self.records()['gcc'])
                if kind=='refusal': record['refusals'][0]['diagnostic']['code'] = 'S_SYNTAX'
                elif kind=='admission': record['controls'][0]['admitted'] = False
                elif kind=='duplicate': record['controls'][1] = deepcopy(record['controls'][0])
                elif kind=='pin': record['source_state_end']['commit'] = 'different'
                else:
                    command = next(c for c in record['commands'] if c['label']=='deque-inline-sanitized')
                    if kind=='sanitizer': command.update(stderr='runtime error', stderr_bytes=13)
                    else: command['stdout'] = '{}\n'
                evidence.validate(record)


if __name__ == '__main__': unittest.main()
