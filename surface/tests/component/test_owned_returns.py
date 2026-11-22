"""Direct wrapper-return Source checks with synthetic provider; runtime is separate."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check
from surface.tests.owned_wrapper_cases import WrapperCase, at, emitted, expression_types, product
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/returns'


class OwnedReturns(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_frozen_source_admits_without_executing_six_histories(self):
        self.assertEqual(len(self.packet['cases']), 6)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assert_entry(model)
            for helper, names in [('forward', ('next',)), ('rebuild', ('guarded', 'rebuilt'))]:
                fn = model.functions[helper]
                self.assertEqual(fn['result'], 'Bundle')
                self.assertEqual(fn['parameters'][0], ['bundle', 'Bundle'])
                self.assertEqual(fn['access']['bundle'], 'take')
                self.assertNotIn(fn['result'], model.observation['resources'])
                types = expression_types(model, helper)
                for name in names:
                    self.assertEqual(types[at(self.source, 'return ' + name + ';', name)], fn['result'])

    def test_four_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            source = self.source
            if 'old' in row:
                self.assertEqual(source.count(row['old']), 1)
                source = source.replace(row['old'], row['new'])
            with self.subTest(actor=row['id']):
                source += row.get('append', '')
                if row['id'] == 'ordinary-copy-remains-refused':
                    self.checked(source)
                else:
                    self.refused(source, row['expected_code_forecast'])

    def test_named_input_can_be_returned_but_consumed_old_name_cannot(self):
        source = self.source.replace('next := rebuild(bundle,flow);\n    return next;', 'return bundle;')
        self.checked(source)
        self.refused(self.source.replace('return next;', 'return bundle;'), 'S_RESOURCE')

    def test_return_requires_a_live_value_of_the_declared_type(self):
        self.refused(self.source.replace('return next;', 'return rebuild(bundle,flow);'), 'S_RESOURCE')
        self.refused(self.source.replace('return rebuilt;', 'return Bundle(child,stamp,ready);'), 'S_RESOURCE')
        self.refused(self.source.replace('next := forward(bundle,flow,gate);',
                                        'bundle = forward(bundle,flow,gate);'), 'S_NAME')
        self.refused(self.source.replace('return consume(next);', 'return Err(0);'), 'S_RESOURCE')

    def test_wrapped_public_factory_and_other_nominal_results_stay_closed(self):
        self.refused(self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)->Bundle',
                                        'forward(take bundle:Bundle,flow:Flow,gate:Wide)->Result[Bundle,Code]'),
                     'S_RESULT')
        self.refused(self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)->Bundle',
                                        'forward(flow:Flow,gate:Wide)->Bundle'), 'S_NAME')
        source = self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)->Bundle',
                                     'forward(take bundle:Bundle,flow:Flow,gate:Wide)->OtherBundle')
        self.refused(source + '\nrecord OtherBundle { data:Numbers; stamp:Meta; ready:Bool; }\n', 'S_TYPE')

    def test_both_emitters_keep_typed_wrapper_return_workers(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            core_name = product(model)['coreName']
            for core, mapping in emitted(model):
                self.assertIn('private resource ' + core_name + ' ', core)
                self.assertIn('move ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)

    def test_existing_restrictive_single_owner_profile_sees_wrapper_producer(self):
        with self.assertRaises(Diagnostic) as caught:
            check(self.source, provider(), single_owner_functions=['forward'])
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_inferred_scalar_extras_preserve_public_api(self):
        source = self.source.replace('forward(take bundle:Bundle,flow:Flow,gate:Wide)',
                                     'forward(take bundle:Bundle,flow,gate)')
        source = source.replace('rebuild(take bundle:Bundle,flow:Flow)', 'rebuild(take bundle:Bundle,flow)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = model.functions['forward']
            self.assertEqual([ty for _, ty in fn['parameters']],
                             ['Bundle', 'Flow', 'Wide'])


if __name__ == '__main__':
    unittest.main()
