"""Preserve the frozen Fault/refusal/guard/publication distinctions."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

CORPUS = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission/faults.json'


def validate(data):
    assert data['status'] == 'frozen-before-fault-receiver-implementation'
    assert data['admission'] == 'normal-closed'
    families = {f['id']: f for f in data['families']}
    assert len(families) == len(data['families']) == 16
    wanted = set()
    total = 0
    for order in (['Err', 'Ok'], ['Ok', 'Err']):
        suffix = order[0].lower() + '-first'
        tags = {name: i for i, name in enumerate(order)}
        for layout in ('separate', 'shared'):
            name = 'dynamic-' + layout + '-' + suffix
            wanted.add(name)
            family = families[name]
            assert family['order'] == order and family['layout'] == layout
            assert family['inputs'] == 1 and family['width'] == 4
            assert len(family['cases']) == 24
            rows = {(c['entry'], c['inputs'][0]): c for c in family['cases']}
            assert len(rows) == 24
            fault_lines = {'crash': family['provider'].splitlines().index('crash:') + 2,
                           'filled_crash': family['provider'].splitlines().index('filled_crash:') + 5}
            for entry in ('run', 'ignore'):
                for mode in (*range(11), 18446744073709551615):
                    row = rows[entry, mode]
                    words = {0: [tags['Err'], 4, 0, 0], 1: [tags['Ok'], 1, 2, 3],
                             7: [tags['Ok'], 0, 9, 0], 9: [tags['Err'], 9, 0, 0]}.get(mode, [])
                    expected_fault = ({'procedure': 'interrupt', 'line': 3} if mode == 3 else
                        {'procedure': 'deliver', 'line': fault_lines['crash' if mode == 2 else 'filled_crash']}
                        if mode in (2, 8) else None)
                    assert row['ok'] is bool(words)
                    assert row['words'] == ([7] if entry == 'ignore' and words else words)
                    assert row['fault'] == expected_fault
        for kind in ('ok', 'err', 'fault', 'invalid', 'empty-fault', 'empty-err'):
            name = 'zero-' + kind + '-' + suffix
            wanted.add(name)
            family = families[name]
            assert family['order'] == order and family['inputs'] == 0
            assert family['width'] == (1 if kind.startswith('empty') else 4)
            assert len(family['cases']) == 2
            for row in family['cases']:
                assert row['inputs'] == [] and row['entry'] in ('run', 'ignore')
                words = ([tags['Ok'], 1, 2, 3] if kind == 'ok' else [tags['Err'], 4, 0, 0]
                         if kind == 'err' else [tags['Err']] if kind == 'empty-err' else [])
                assert row['ok'] is bool(words)
                assert row['words'] == ([7] if row['entry'] == 'ignore' and words else words)
                expected_fault = ({'procedure': 'deliver', 'line': family['provider'].splitlines().index('  fault') + 1}
                                  if 'fault' in kind else None)
                assert row['fault'] == expected_fault
    assert set(families) == wanted
    for family in families.values():
        assert family['provider'].startswith('import storage\n')
        assert {c['entry'] for c in family['cases']} == {'run', 'ignore'}
        assert len({c['id'] for c in family['cases']}) == len(family['cases'])
        assert 'ignored:=deliver(' in family['source']
        total += len(family['cases'])
    assert total == 120


class WordFaultOracle(unittest.TestCase):
    def test_frozen_cases_distinguish_ordinary_err_core_fault_and_source_traps(self):
        validate(json.loads(CORPUS.read_text()))

    def test_invalid_ignored_payloads_and_zero_input_faults_remain_observable(self):
        data = json.loads(CORPUS.read_text())
        for family in data['families']:
            for row in family['cases']:
                if row['fault'] or (row['entry'] == 'ignore' and family['kind'] == 'invalid'):
                    self.assertFalse(row['ok'])
                    self.assertEqual(row['words'], [])

    def test_missing_fault_or_fabricated_result_cannot_weaken_the_contract(self):
        for defect in ('family', 'fault', 'ignore', 'padding'):
            data = json.loads(CORPUS.read_text())
            if defect == 'family':
                data['families'].pop()
            else:
                row = next(c for c in data['families'][0]['cases']
                           if c['id'] == {'fault': 'run-mode3', 'ignore': 'ignore-mode4', 'padding': 'run-mode0'}[defect])
                if defect == 'fault':
                    row['fault'] = None
                elif defect == 'ignore':
                    row.update(ok=True, words=[7])
                else:
                    row['words'][-1] = 9
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
