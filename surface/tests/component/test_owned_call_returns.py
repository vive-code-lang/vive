"""Private product call-return Source checks; synthetic provider, runtime separate."""
from pathlib import Path
import unittest

from surface.tests.native import request
from surface.tests.owned_wrapper_cases import WrapperCase, at, emitted, expression_types, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/call-returns'


class OwnedCallReturns(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_seven_frozen_contexts_admit_without_runtime_observations(self):
        self.assertEqual(len(self.packet['cases']), 7)
        self.assertEqual(self.packet['classification']['reused_histories'], 6)
        self.assertEqual(self.packet['classification']['additive_argument_timing_contexts'], 1)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assert_entry(model)
            for helper, callee, result in [('relay', 'convert_bundle', 'Tagged'), ('factory_relay', 'wrap', 'Raw')]:
                fn = model.functions[helper]
                self.assertIn(callee, fn['calls'])
                self.assertEqual(fn['result'], result)
                types = expression_types(model, helper)
                self.assertEqual(types[at(self.source, 'return ' + callee + '(', callee)], result)

    def test_five_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            source = self.source.replace(row['old'], row['new']) + row.get('append', '')
            with self.subTest(actor=row['id']):
                if row['id'] == 'direct-constructor-return-remains-closed':
                    self.checked(source)
                else:
                    self.refused(source, row['expected_code_forecast'])

    def test_scalar_inference_preserves_api_and_exact_callee_contract(self):
        source = self.source.replace('relay(take raw:Raw,tag:Meta,flow:Flow,gate:Wide)',
                                     'relay(take raw:Raw,tag,flow,gate)')
        source = source.replace('factory_relay(take child:Numbers,stamp:Meta,ready:Bool)',
                                'factory_relay(take child:Numbers,stamp,ready)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = model.functions['relay']
            self.assertEqual([ty for _, ty in fn['parameters']],
                             ['Raw', 'Meta', 'Flow', 'Wide'])

    def test_nested_actual_requires_exact_nominal_and_can_move_by_name(self):
        self.refused(self.source.replace('convert_bundle(raw,tag,flow,guard_gate(gate,flow))',
                                        'convert_bundle(wrap(raw,tag,true),tag,flow,gate)'), 'S_TYPE')
        self.checked(self.source.replace('return consume(tagged);',
                                        'alias := tagged; return consume(alias);'))

    def test_public_modes_and_owning_result_remain_closed(self):
        self.refused(self.source.replace('relay(take raw:Raw,', 'pub relay(take raw:Raw,'), 'S_VISIBILITY')
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('relay(take raw:Raw,', f'relay({mode} raw:Raw,'), 'S_RESOURCE')
        self.refused(self.source.replace('gate:Wide)->Tagged {\n    return convert_bundle',
                                        'gate:Wide)->Result[Tagged,Code] {\n    return convert_bundle'),
                     'S_RESULT')

    def test_admitted_routing_fault_same_api_without_behavior_credit(self):
        row = self.packet['admitted_fault']
        self.assertEqual(self.source.count(row['old']), 1)
        source = self.source.replace(row['old'], row['new'])
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))

    def test_authored_sites_locate_product_call_returns(self):
        report = request('authoring-sites', **self.checked().fields)
        for name, callee in [('relay', 'convert_bundle'), ('factory_relay', 'wrap')]:
            rows = [row for row in report['statements'] if row['function']['name'] == name]
            row, = rows
            self.assertEqual(row['head_span'][:2], list(at(self.source, 'return ' + callee, 'return')))

    def test_both_emitters_keep_distinct_typed_outputs(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for core, mapping in emitted(model):
                for kind in ('Raw', 'Tagged'):
                    self.assertIn('private resource ' + product(model, kind)['coreName'] + ' ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
