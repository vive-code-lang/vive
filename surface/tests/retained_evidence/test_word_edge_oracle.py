"""Independent literal checks for Bool transport and genuinely empty arguments."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import unittest

CORPUS = Path(__file__).resolve().parents[1] / 'libraries/multi-output/edge-values/cases.json'


def validate(data):
    assert data['status'] == 'frozen-before-edge-receiver-implementation'
    assert data['admission'] == 'normal-closed' and data['word_max'] == 2**64-1
    patterns = {''.join(p) for n in range(1, 4) for p in product('BN', repeat=n) if 'B' in p}
    assert {''.join(p) for p in data['patterns']} == patterns and len(data['families']) == 70
    shapes = set()
    total = manual = constants = 0
    for family in data['families']:
        order = family['order']
        assert order in (['Err', 'Ok'], ['Ok', 'Err'])
        assert family['width'] == 1 + max(len(family['good']), len(family['bad']))
        assert family['layout'] in ('separate', 'shared')
        if family['id'].startswith('bool-'):
            shapes.add((''.join(family['good']), family['layout'], tuple(order)))
            assert family['bad'] == family['good'][::-1]
        seen = set()
        for case in family['cases']:
            entry, inputs = case['entry'], case['inputs']
            key = entry, tuple(inputs)
            assert key not in seen
            seen.add(key)
            assert entry in ('run', 'ignore')
            if family['kind'] == 'constant':
                assert inputs == []
                variant, values = family['variant'], family['values']
                invalid_entry = False
            else:
                assert len(inputs) == 3
                raw, mode, which = inputs
                invalid_entry = mode not in (0, 1) or which not in range(3)
                variant = 'Ok' if mode == 1 else 'Err'
                kinds = family['good' if variant == 'Ok' else 'bad']
                values = [raw if i == which else i % 2 if k == 'B' else (0 if mode else 30)+10*i
                          for i, k in enumerate(kinds)]
            kinds = family['good' if variant == 'Ok' else 'bad']
            assert len(values) == len(kinds)
            trap = invalid_entry
            for i, (kind, value) in enumerate(zip(kinds, values)):
                low = 0 if kind == 'B' else (0 if variant == 'Ok' else 30)+10*i
                high = 1 if kind == 'B' else low+9
                trap |= not low <= value <= high
            assert case.get('trap', False) is trap
            if trap:
                assert 'words' not in case
            else:
                expected = [order.index(variant), *values, *([0]*(family['width']-1-len(values)))]
                assert case['words'] == (expected if entry == 'run' else [inputs[0] if inputs else 7])
        assert all((entry, tuple(c['inputs'])) in seen for c in family['cases'] for entry in ('run', 'ignore'))
        total += len(seen)*6
        manual += sum(c['entry'] == 'run' for c in family['cases'])
        constants += family['kind'] == 'constant'
    assert shapes == {(p, layout, order) for p in patterns for layout in ('separate', 'shared')
                      for order in (('Err', 'Ok'), ('Ok', 'Err'))}
    assert constants == 22 and data['planned_source_consumers'] == 840 and data['planned_manual_controls'] == 70
    assert data['planned_reference_observations'] == total+manual
    assert data['planned_native_observations'] == 3*(total+manual)


class WordEdgeOracle(unittest.TestCase):
    def test_mutant_predictions_remain_distinct_from_original_literals(self):
        families = {f['id']: f for f in json.loads(CORPUS.read_text())['families']}
        manifest = json.loads(CORPUS.with_name('mutants.json').read_text())
        self.assertEqual(len(manifest['mutants']), 5)
        self.assertEqual(manifest['planned_programs'], 30)
        self.assertEqual(manifest['planned_reference_observations'], 30)
        self.assertEqual(manifest['planned_native_observations'], 90)
        for mutation in manifest['mutants']:
            case = next(c for c in families[mutation['family']]['cases'] if c['id'] == mutation['case'])
            self.assertEqual(mutation['intended'], dict(inputs=case['inputs'], ok=not case.get('trap', False),
                                                      words=case.get('words', []), fault=None))
            self.assertNotEqual(mutation['intended'], mutation['mutated'])
            self.assertEqual(mutation['intended']['inputs'], mutation['mutated']['inputs'])

    def test_bounded_profile_preserves_candidate_literals_and_defers_wide_inputs(self):
        data = json.loads(CORPUS.read_text())
        profile = json.loads(CORPUS.with_name('bounded32.json').read_text())
        self.assertEqual(profile['word_domain'], [0, 2**32-1])
        self.assertEqual(profile['candidate_freeze'], '04cf8ada')
        rows = {r['family']: r for r in profile['families']}
        selected = deferred = added = total = manual = 0
        for family in data['families']:
            row = rows.pop(family['id'])
            keep = [c for c in family['cases'] if not c['inputs'] or c['inputs'][0] <= 2**32-1]
            self.assertEqual(row['selected_case_ids'], [c['id'] for c in keep])
            selected += len(keep)
            deferred += len(family['cases'])-len(keep)
            added += len(row['additional_literals'])
            family['cases'] = keep + row['additional_literals']
            total += len(family['cases'])*6
            manual += sum(c['entry'] == 'run' for c in family['cases'])
            self.assertTrue(all(not c['inputs'] or c['inputs'][0] <= 2**32-1 for c in family['cases']))
        self.assertFalse(rows)
        self.assertEqual((selected, deferred, added), (profile['selected_original_literals'],
                         profile['deferred_original_literals'], profile['additional_literals']))
        self.assertGreater(deferred, 0)
        self.assertEqual(added, 576)
        data['planned_reference_observations'] = total+manual
        data['planned_native_observations'] = 3*(total+manual)
        self.assertEqual(profile['planned_reference_observations'], total+manual)
        self.assertEqual(profile['planned_native_observations'], 3*(total+manual))
        validate(data)

    def test_literals_cover_bool_patterns_empty_arguments_and_both_consumers(self):
        validate(json.loads(CORPUS.read_text()))

    def test_noncanonical_bool_does_not_become_truthy_when_ignored(self):
        data = json.loads(CORPUS.read_text())
        family = next(f for f in data['families'] if f['id'] == 'zero-invalid-err-err')
        self.assertEqual(family['cases'], [dict(id='run-fixed', entry='run', inputs=[], trap=True),
                                         dict(id='ignore-fixed', entry='ignore', inputs=[], trap=True)])
        family = next(f for f in data['families'] if f['id'] == 'zero-empty-ok-err')
        self.assertEqual(family['cases'][0]['words'], [1, 0, 0, 0])
        self.assertEqual(family['cases'][1]['words'], [7])

    def test_missing_coverage_changed_truth_and_dummy_inputs_are_rejected(self):
        raw = json.loads(CORPUS.read_text())
        for defect in ('family', 'bool', 'dummy'):
            data = deepcopy(raw)
            if defect == 'family':
                data['families'].pop()
            else:
                family = next(f for f in data['families'] if f['id'] == 'zero-invalid-err-err')
                if defect == 'dummy':
                    family['cases'][0]['inputs'] = [0]
                else:
                    family['cases'][1].pop('trap')
                    family['cases'][1]['words'] = [7]
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
