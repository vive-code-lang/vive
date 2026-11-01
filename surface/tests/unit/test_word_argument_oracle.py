"""Independent weighted-value, parameter-order and snapshot literal contract."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

CORPUS = Path(__file__).resolve().parents[1] / 'libraries/multi-output/admission/arguments.json'


def validate(data):
    assert data['status'] == 'frozen-before-argument-fixture-and-receiver-implementation'
    assert data['admission'] == 'normal-closed'
    counts = [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 31, 32, 63, 64]
    assert data['parameter_counts'] == counts and data['input_domain'] == [0, 9]
    assert data['total_domain'] == [0, 20000] and 9*sum(range(1, 65)) == 18720
    shapes = set()
    reference = 0
    for family in data['families']:
        arity, fixed, order = family['arity'], family['constant_exit'], tuple(family['order'])
        assert arity in counts and order in (('Err', 'Ok'), ('Ok', 'Err'))
        assert fixed in ('Err', 'Ok') if arity == 0 else fixed is None
        key = arity, fixed, order
        assert key not in shapes
        shapes.add(key)
        seen = set()
        for case in family['cases']:
            entry, inputs = case['entry'], case['inputs']
            assert entry in ('run', 'ignore', 'alias')
            assert len(inputs) == (1 if entry == 'alias' and arity else arity)
            key = entry, tuple(inputs)
            assert key not in seen
            seen.add(key)
            trap = any(n not in range(10) for n in inputs)
            assert case.get('trap', False) is trap
            if trap:
                assert 'words' not in case
            else:
                args = inputs*arity if entry == 'alias' and arity else inputs
                total = sum((index+1)*value for index, value in enumerate(args))
                assert total <= 18720
                variant = fixed if not arity else 'Err' if args[0] == 0 else 'Ok'
                payload = [total, args[0] if args else 0, args[-1] if args else 0] if variant == 'Ok' else [total, 0, 0]
                assert case['words'] == ([inputs[0] if inputs else 7] if entry == 'ignore' else [order.index(variant), *payload])
        for entry in ('run', 'ignore'):
            if arity:
                for index in range(arity):
                    invalid = [1]*arity
                    invalid[index] = 10
                    assert (entry, tuple(invalid)) in seen
            else:
                assert (entry, ()) in seen
        if arity:
            assert all(('alias', (seed,)) in seen for seed in (0, 1, 9, 10, 2**64-1))
        reference += len(seen)*6 + sum(c['entry'] == 'run' for c in family['cases'])
    assert shapes == {(n, fixed, order) for n in counts for fixed in (('Err', 'Ok') if n == 0 else (None,))
                      for order in (('Err', 'Ok'), ('Ok', 'Err'))}
    assert len(data['families']) == data['planned_manual_controls'] == 30
    assert data['planned_source_consumers'] == 540
    assert data['planned_reference_observations'] == reference
    assert data['planned_native_observations'] == reference*3


class WordArgumentOracle(unittest.TestCase):
    def test_frozen_mutations_preserve_literals_and_distinguish_provider_scope(self):
        families = {f['id']: f for f in json.loads(CORPUS.read_text())['families']}
        manifest = json.loads(CORPUS.with_name('argument-mutants.json').read_text())
        self.assertEqual((manifest['planned_programs'], manifest['planned_reference_observations'],
                          manifest['planned_native_observations']), (24, 24, 72))
        self.assertEqual(len(manifest['mutants']), 4)
        self.assertEqual(sum(m['scope'] == 'provider' for m in manifest['mutants']), 1)
        for mutation in manifest['mutants']:
            case = next(c for c in families[mutation['family']]['cases'] if c['id'] == mutation['case'])
            intended = dict(inputs=case['inputs'], ok=not case.get('trap', False), words=case.get('words', []), fault=None)
            self.assertEqual(mutation['intended'], intended)
            self.assertNotEqual(mutation['mutated'], intended)
            self.assertEqual(mutation['mutated']['inputs'], intended['inputs'])

    def test_all_literals_cover_order_snapshots_arity_and_each_invalid_input(self):
        validate(json.loads(CORPUS.read_text()))

    def test_known_wide_and_alias_answers_preserve_all_contributions(self):
        data = json.loads(CORPUS.read_text())
        family = next(f for f in data['families'] if f['id'] == 'args64-err')
        run = next(c for c in family['cases'] if c['entry'] == 'run' and c['inputs'] == [9]*64)
        alias = next(c for c in family['cases'] if c['entry'] == 'alias' and c['inputs'] == [9])
        self.assertEqual(run['words'], [1, 18720, 9, 9])
        self.assertEqual(alias['words'], run['words'])

    def test_missing_invalid_position_wrong_total_and_dummy_inputs_are_rejected(self):
        original = json.loads(CORPUS.read_text())
        for defect in ('position', 'total', 'dummy'):
            data = deepcopy(original)
            if defect == 'dummy':
                data['families'][0]['cases'][0]['inputs'] = [0]
            else:
                family = next(f for f in data['families'] if f['id'] == 'args64-err')
                if defect == 'position':
                    family['cases'].remove(next(c for c in family['cases'] if c['entry'] == 'run' and c.get('trap')))
                else:
                    case = next(c for c in family['cases'] if c['entry'] == 'alias' and c['inputs'] == [9])
                    case['words'][1] -= 9
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                validate(data)


if __name__ == '__main__':
    unittest.main()
