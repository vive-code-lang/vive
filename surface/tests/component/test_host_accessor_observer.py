"""Text-only observer controls. No Source/Core/Rust compilation or execution."""
from copy import deepcopy
from importlib import import_module
import json
from pathlib import Path
import unittest
from unittest.mock import patch

observer = import_module('surface.tests.host-ordering.algorithm.accessor_observer')
HERE = Path(__file__).resolve().parents[1] / 'host-ordering'
PLAN = json.loads((HERE / 'algorithm/accessor-source-plan.json').read_text())
WRAPPERS = {row['entry']: row for row in PLAN['wrappers']}
BEHAVIOR = {row['id']: row for row in json.loads((HERE / 'behavior.json').read_text())['cases']}


def inputs(case):
    wrapper = WRAPPERS[case['entry']]
    roots = [name for name, kind in wrapper['api']['parameters'] if type(kind) is dict]
    return dict(id=case['id'], words=deepcopy(case['words']),
                **{name: deepcopy(BEHAVIOR[case['input']][name]) for name in roots})


class HostAccessorObserverTests(unittest.TestCase):
    def test_all_frozen_shapes_use_concrete_lifetime_and_only_selected_roots(self):
        for entry, wrapper in WRAPPERS.items():
            with self.subTest(entry=entry):
                cases = [row for row in PLAN['cases'] if row['entry'] == entry]
                text = observer.render_observer(wrapper, [inputs(row) for row in cases])
                self.assertIn('let evaluate: ' + wrapper['rust_signature'] + ' = generated::evaluate::<Binding>;', text)
                self.assertIn("fn checked_evaluate<'call>(", text)
                self.assertNotIn("for<'call>", text)
                self.assertNotIn('@', text)
                for kind in ('Order', 'Index'):
                    selected = kind in wrapper['selected_hosts']
                    self.assertEqual('struct ' + kind + ' {' in text, selected)
                    self.assertEqual('    type ' + kind + ' = ' + kind + ';' in text, selected)
                    self.assertEqual('before_' + kind.lower() in text, selected)

    def test_ordered_scalar_arguments_are_values_not_borrows(self):
        wrapper = WRAPPERS['compare_names']
        row = inputs(next(x for x in PLAN['cases'] if x['entry'] == 'compare_names'))
        row['words'] = {'field': 303, 'condition': 101, 'segment': 202}
        text = observer.render_observer(wrapper, [row])
        self.assertIn(',101u64,202u64,303u64)', text)
        self.assertIn('evaluate(order,index,condition,segment,field)', text)
        self.assertIn('let (order,index,condition,segment,field) = input(selected);', text)
        self.assertIn('std::hint::black_box(condition),std::hint::black_box(segment),std::hint::black_box(field)', text)
        self.assertNotIn('black_box(&condition)', text)

    def test_full_word_boundary_is_not_rejected_by_the_observer(self):
        row = inputs(PLAN['entry_boundary'])
        text = observer.render_observer(WRAPPERS['read_order_desc'], [row])
        self.assertIn('18446744073709551615u64', text)

    def test_publication_preserves_actual_error_padding_and_success_zero(self):
        wrapper = WRAPPERS['read_order_path_length']
        rows = [inputs(x) for x in PLAN['cases'] if x['entry'] == wrapper['entry']]
        text = observer.render_observer(wrapper, rows)
        self.assertIn('Some((tag,value)) => publish(true,Some(tag),Some(value),counts,unchanged)', text)
        self.assertIn('None => publish(false,None,None,counts,unchanged)', text)
        self.assertNotIn('Some(0)', text)
        self.assertNotIn('expected', text)
        self.assertLess(text.index('let before_order = order.clone();'), text.index('let (result,counts) = measure('))
        self.assertLess(text.index('let (result,counts) = measure('), text.index('let unchanged ='))

    def test_exact_utf8_inputs_have_no_source_text_injection(self):
        row = inputs(next(x for x in PLAN['cases'] if x['id'] == 'names-nul-equal'))
        text = observer.render_observer(WRAPPERS['compare_names'], [row])
        self.assertIn('vec![97,0,98]', text)
        row['order']['conditions'][0]['fields'] = ['\"; panic!("not source"); é']
        text = observer.render_observer(WRAPPERS['compare_names'], [row])
        self.assertNotIn('panic!("not source")', text)
        self.assertIn('195,169]', text)

    def test_refuse_changed_or_unknown_wrapper_shapes(self):
        base = WRAPPERS['compare_names']
        mutations = [lambda w: w.update(entry='unknown'),
                     lambda w: w.update(rust_signature="for<'call> fn(&'call Order) -> u64"),
                     lambda w: w['api']['parameters'].reverse(),
                     lambda w: w['api']['parameters'].append(deepcopy(w['api']['parameters'][0])),
                     lambda w: w['api']['access'].update(condition='view'),
                     lambda w: w.update(selected_hosts=['Order', 'Condition']),
                     lambda w: w.update(expected=[1, 0])]
        for change in mutations:
            wrapper = deepcopy(base); change(wrapper)
            with self.subTest(wrapper=wrapper), self.assertRaises(ValueError):
                observer.render_observer(wrapper, [])

    def test_refuse_duplicate_unknown_missing_or_expected_input_fields(self):
        wrapper = WRAPPERS['read_order_desc']
        base = inputs(next(x for x in PLAN['cases'] if x['entry'] == wrapper['entry']))
        cases = [[], [base, deepcopy(base)], [dict(base, expected=[1, 0])],
                 [dict(base, index={'fields': []})], [dict(base, words={})],
                 [dict(base, words={'condition': 0, 'field': 0})],
                 [{key: value for key, value in base.items() if key != 'order'}],
                 [dict(base, id='')], [dict(base, id=True)]]
        for rows in cases:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                observer.render_observer(wrapper, rows)

    def test_refuse_non_u64_and_malformed_hosts(self):
        wrapper = WRAPPERS['read_order_desc']
        base = inputs(next(x for x in PLAN['cases'] if x['entry'] == wrapper['entry']))
        for value in (True, -1, 18446744073709551616, 0.0, '0', None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                observer.render_observer(wrapper, [dict(base, words={'condition': value})])
        for value in ([], {}, {'conditions': [0]}, {'conditions': [{'fields': [], 'desc': 1}]},
                      {'conditions': [{'fields': [3], 'desc': False}]}):
            with self.subTest(value=value), self.assertRaises(ValueError):
                observer.render_observer(wrapper, [dict(base, order=value)])

    def test_trusted_template_drift_refuses(self):
        wrapper = WRAPPERS['read_index_count']
        rows = [inputs(next(x for x in PLAN['cases'] if x['entry'] == wrapper['entry']))]
        for text in (observer.native.RUST_OBSERVER.replace(observer.ORDER_BINDING, ''),
                     observer.native.RUST_OBSERVER + observer.INDEX_RECORDS,
                     observer.native.RUST_OBSERVER.replace('@PARAMETER_NAMES@', 'wrong')):
            with self.subTest(template=text), patch.object(observer.native, 'RUST_OBSERVER', text), self.assertRaises(ValueError):
                observer.render_observer(wrapper, rows)


if __name__ == '__main__':
    unittest.main()
