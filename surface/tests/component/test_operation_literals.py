"""Literal binding cannot hide a pending duty, a receipt or a branch result."""
from dataclasses import replace
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from component.test_operation_calls import actuals, plan
from compiler.operation_calls import Slot
from compiler.operation_literals import specialize


class OperationLiterals(unittest.TestCase):
    def test_split_result_and_refusal_keep_their_exact_independent_roles(self):
        source, a = plan(), actuals()
        del a['value']
        specialized = specialize(source, {'value': 0})
        self.assertEqual(specialized.boundary.roles('entry'), ('slot', 'both', 'notice'))
        self.assertEqual(specialized.boundary.roles('ok'), ('slot', 'data', 'late'))
        self.assertEqual(specialized.boundary.roles('err'), ('slot', 'both'))
        bound = specialized.bind(a)
        live = {a[k] for k in ('slot', 'both', 'notice')}
        unrelated = Slot('untouched', 'Other')
        self.assertEqual(bound.advance(live | {unrelated}, 'ok'), {a[k] for k in ('slot', 'data', 'late')} | {unrelated})
        self.assertEqual(bound.advance(live | {unrelated}, 'err'), {a[k] for k in ('slot', 'both')} | {unrelated})
        self.assertEqual([value for _, value in bound.initializers], [0])
        self.assertEqual(source.roles('entry'), ('slot', 'both', 'notice', 'value'))

    def test_submission_refusal_still_returns_ready_and_backing(self):
        p = specialize(plan('submit'), {'allow': 1})
        self.assertEqual(p.boundary.roles('err'), ('slot', 'ready', 'data'))
        self.assertEqual(p.boundary.roles('ok'), ('slot', 'op'))

    def test_resource_unknown_and_nonretained_bindings_refuse(self):
        for role in ('slot', 'both', 'notice', 'data', 'late', 'missing'):
            with self.subTest(role=role), self.assertRaises(ValueError):
                specialize(plan(), {role: 0})
        for edge in ('entry', 'ok', 'err'):
            p = plan()
            fields = tuple(replace(f, **{edge: False}) if f.name == 'value' else f for f in p.formals)
            with self.subTest(edge=edge), self.assertRaises(ValueError):
                specialize(replace(p, formals=fields), {'value': 0})

    def test_literal_precision_and_bool_do_not_silently_coerce(self):
        for value in (-1, 2**64, True, 0.0, '0', None):
            with self.subTest(value=value), self.assertRaises(ValueError): specialize(plan(), {'value': value})
        for value in (0, 2**64-1):
            self.assertEqual(specialize(plan(), {'value': value}).literals, (('value', value),))

    def test_bound_inputs_cannot_smuggle_siblings_or_hidden_scratch(self):
        p, a = specialize(plan(), {'value': 0}), actuals()
        with self.assertRaises(ValueError): p.bind(a)
        del a['value']
        sibling = Slot(a['slot'].name, a['slot'].core_type)
        wrong = dict(a, notice=Slot('notice', 'Receipt<Target>', sibling))
        with self.assertRaisesRegex(ValueError, 'different exact view'): p.bind(wrong)
        bound = p.bind(a)
        live = {a[k] for k in ('slot', 'both', 'notice')}
        with self.assertRaisesRegex(ValueError, 'scratch'): bound.advance(live | {bound.initializers[0][0]}, 'ok')
        for invalid in (live - {a['notice']}, live | {a['late']}):
            with self.assertRaisesRegex(ValueError, 'entry occupancy'): bound.advance(invalid, 'ok')
        for outcome in ('fault', 'cancel', 'abandon'):
            with self.assertRaises(ValueError): bound.advance(live, outcome)


if __name__ == '__main__':
    unittest.main()
