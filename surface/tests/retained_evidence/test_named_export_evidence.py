"""Composition qualification must retain the oracle, refusals and actual receipts."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import unittest

HERE = Path(__file__).parents[1]
spec = importlib.util.spec_from_file_location('named_export_evidence', HERE/'named-exports/evidence.py')
evidence = importlib.util.module_from_spec(spec); spec.loader.exec_module(evidence)
REPORT = HERE.parents[1]/'docs/spec/results/surface-named-exports.json'


class NamedExportEvidence(unittest.TestCase):
    def records(self):
        return evidence.expand(json.loads(REPORT.read_text()))

    def test_both_compilers_and_compatibility(self):
        records = self.records()
        self.assertEqual(set(records['qualified']), {'clang', 'gcc'})
        for record in records['qualified'].values(): evidence.validate(record)
        evidence.validate_compatibility(records['compatibility'])

    def test_integrated_checker_repeats_the_original_observations(self):
        records = self.records()
        self.assertEqual(set(records['reconciled']), {'clang', 'gcc'})
        for cc, record in records['reconciled'].items():
            evidence.validate(record)
            self.assertEqual(record['source_state_start']['commit'],
                             '06d9611c2f6ddc16a3c60cf37334b7d4ea4e1880')
            self.assertEqual(record['core_tools_built_from'], record['source_state_start']['commit'])
            for field in ('reference', 'native', 'controls'):
                self.assertEqual(record[field], records['qualified'][cc][field])

    def test_missing_or_changed_execution_rejects(self):
        for kind in ('value', 'mixed', 'total', 'pin', 'private'):
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                record = deepcopy(self.records()['qualified']['clang'])
                if kind=='value': record['reference']['helpers-inline-inline'][0]['words'][0] = 0
                elif kind=='mixed': record['native'].pop('application-inline-shared-O2')
                elif kind=='total': record['native_count'] -= 1
                elif kind=='pin': record['source_state_end']['commit'] = 'different'
                else: record['refusals'][0]['diagnostic'] = 'unrelated syntax error'
                evidence.validate(record)

    def test_expanded_core_receiver_keeps_every_observation(self):
        records = self.records()
        self.assertEqual(set(records['expanded_core']), {'clang', 'gcc'})
        for cc, record in records['expanded_core'].items():
            evidence.validate(record)
            self.assertEqual(record['source_state_start']['commit'],
                             'a25425fbcff3e88c83f8b4c54cbe4c4c44b2158b')
            self.assertEqual(record['core_tools_built_from'], record['source_state_start']['commit'])
            for field in ('reference', 'native', 'controls'):
                self.assertEqual(record[field], records['qualified'][cc][field])

    def test_weakened_controls_and_sanitizer_receipts_reject(self):
        for kind in ('admission', 'duplicate', 'sanitizer', 'observation'):
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                record = deepcopy(self.records()['qualified']['gcc'])
                if kind=='admission': record['controls'][0]['admitted'] = False
                elif kind=='duplicate': record['controls'][1] = deepcopy(record['controls'][0])
                else:
                    command = next(c for c in record['commands'] if c['label']=='application-inline-shared-sanitized')
                    if kind=='sanitizer': command.update(stderr='runtime error', stderr_bytes=13)
                    else: command['stdout'] = '{}\n'
                evidence.validate(record)


if __name__ == '__main__': unittest.main()
