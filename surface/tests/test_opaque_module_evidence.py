"""Retained native qualification must keep independent values and controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.collections.opaque import evidence

REPORT = Path(__file__).resolve().parents[2]/'docs/spec/results/surface-opaque-resource-modules.json'


class OpaqueModuleEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records = evidence.expand(json.loads(REPORT.read_text()))

    def test_source_and_tool_pins_match_actual_qualification(self):
        for record in [*self.records['vector'].values(), self.records['peer']]:
            self.assertEqual(record['source_state_start'], record['source_state_end'])
            self.assertEqual(record['core_tools_built_from'], '7d5a76c41e7a05e61765cd2be8f72c8ffb108b9f')
            self.assertEqual(record['source_state_start']['commit'], record['core_tools_built_from'])
        for record in self.records['vector'].values(): evidence.validate_vector(record)
        evidence.validate_peer(self.records['peer'])
        evidence.validate_forgery(self.records['forgery'])

    def test_vector_values_allocations_and_mutation_controls_are_required(self):
        for kind in ('value', 'allocation', 'control', 'sanitizer'):
            with self.subTest(kind=kind):
                record = deepcopy(self.records['vector']['clang'])
                if kind=='value': record['reference']['guarded-shared'][0]['words'] = [999]
                elif kind=='allocation': record['native']['library-inline-O0'][0]['live_blocks'] = 1
                elif kind=='control': record['controls'][0]['admitted'] = False
                else:
                    next(c for c in record['commands'] if c['label']=='guarded-shared-sanitized')['stderr'] = 'runtime error'
                with self.assertRaises(AssertionError): evidence.validate_vector(record)

    def test_peer_grid_cannot_hide_missing_calls_or_obligations(self):
        for kind in ('count', 'missing-row', 'allocation', 'sanitizer'):
            with self.subTest(kind=kind):
                record = deepcopy(self.records['peer'])
                if kind=='count': record['counts']['shared']['native'] = 384
                elif kind=='missing-row': record['observations']['inline']['reference'].pop()
                elif kind=='allocation': record['observations']['shared']['gcc'][0]['released_blocks'] = 9
                else:
                    next(c for c in record['commands'] if (c['mode'],c['step'])==('shared','sanitized.jsonl'))['stderr'] = 'runtime error'
                with self.assertRaises(AssertionError): evidence.validate_peer(record)

    def test_failed_toolchain_attempt_remains_failed(self):
        failed = self.records['failed_peer_attempt']
        self.assertEqual(failed['status'], 'failed')
        self.assertNotIn('source_state_end', failed)
        self.assertIn('stdbool.h', failed['error'])
        self.assertEqual(failed['commands'][-1]['exit'], 1)
        self.assertEqual(self.records['failed_forgery_attempt']['status'], 'failed')

    def test_forgery_must_execute_before_and_reject_after_the_correction(self):
        for kind in ('old-value', 'refusal', 'outputs'):
            with self.subTest(kind=kind):
                record = deepcopy(self.records['forgery'])
                if kind=='old-value': record['old']['shared']['native']['gcc'] = []
                elif kind=='refusal': record['refusals'][0]['diagnostic']['code'] = 'S_PARSE'
                else: record['refusals'][0]['outputs_unchanged'] = False
                with self.assertRaises(AssertionError): evidence.validate_forgery(record)


if __name__=='__main__': unittest.main()
