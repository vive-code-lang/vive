"""Retained qualification must reject missing or altered independent evidence."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('libraries.consumed-words.evidence')
expand, validate = evidence.expand, evidence.validate


REPORT = Path(__file__).resolve().parents[2] / 'docs/spec/results/surface-consumed-words.json'


class ConsumedWordEvidence(unittest.TestCase):
    def records(self):
        return expand(json.loads(REPORT.read_text()))

    def test_qualified_observations(self):
        records = self.records()
        self.assertEqual(set(records['qualified']), {'clang', 'gcc'})
        for record in records['qualified'].values():
            validate(record)

    def test_reconciled_values_match_original_execution(self):
        for suffix in ('reconciled', 'current', 'head'):
            replay = expand(json.loads(REPORT.with_name(f'surface-consumed-words-{suffix}.json').read_text()))
            self.assertEqual(set(replay['qualified']), {'clang', 'gcc'})
            for cc, record in replay['qualified'].items():
                validate(record)
                original = self.records()['qualified'][cc]
                self.assertEqual(record['groups'], original['groups'])
                self.assertEqual(record['explicit_val_control'], original['explicit_val_control'])

    def test_changed_or_missing_observations_reject(self):
        original = self.records()['qualified']['clang']
        for kind in ('value', 'input', 'val', 'missing-group', 'missing-profile'):
            with self.subTest(kind=kind), self.assertRaises(AssertionError):
                record = deepcopy(original)
                group = record['groups']['both-inline-exits']
                if kind == 'value': group['reference'][0]['words'][2] = 2
                elif kind == 'input': group['native']['O2'][0]['inputs'][0] = 1
                elif kind == 'val': record['explicit_val_control']['native']['O0'].pop()
                elif kind == 'missing-group': record['groups'].pop('ok-shared-nested')
                else: group['native'].pop('sanitized')
                validate(record)

    def test_false_controls_or_missing_sanitizer_receipts_reject(self):
        original = self.records()['qualified']['clang']
        for kind in ('not-admitted', 'duplicate', 'wrong-value', 'wrong-refusal', 'stderr', 'missing-log'):
            with self.subTest(kind=kind), self.assertRaises((AssertionError, KeyError)):
                record = deepcopy(original)
                controls = record['controls']
                if kind == 'not-admitted': controls[0]['admitted'] = False
                elif kind == 'duplicate': controls[1] = deepcopy(controls[0])
                elif kind == 'wrong-value': controls[1]['native'][0]['words'][2] = 31
                elif kind == 'wrong-refusal': controls[2]['diagnostic'] = 'syntax error'
                else:
                    log = next(c for c in record['commands'] if c['label'] == 'both-inline-exits-sanitized')
                    if kind == 'stderr': log.update(stderr='runtime error', stderr_bytes=13)
                    else: record['commands'].remove(log)
                validate(record)


if __name__ == '__main__':
    unittest.main()
