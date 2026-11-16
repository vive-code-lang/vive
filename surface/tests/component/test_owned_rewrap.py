"""Exact-child rewrap Source controls; synthetic provider, no runtime observations."""
from pathlib import Path
import unittest

from surface.tests.owned_wrapper_cases import WrapperCase, emitted, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/rewrap'


class OwnedRewrap(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_six_frozen_contexts_admit_without_executing_histories(self):
        self.assertEqual(len(self.packet['cases']), 6)
        for direct in (False, True):
            model = self.checked(direct=direct)
            fn = model.functions['convert_bundle']
            before = product(model, fn['parameters'][0][1])
            after = product(model, fn['result'])
            self.assertEqual((before['name'], after['name']), ('Raw', 'Tagged'))
            self.assertNotEqual(before['coreName'], after['coreName'])
            self.assertEqual(before['ownerNominal'], after['ownerNominal'])
            self.assertEqual(before['terminalName'], after['terminalName'])
            self.assertEqual((len(before['metadata']), len(after['metadata'])), (2, 3))
            self.assert_entry(model)

    def test_five_exact_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            source = self.source.replace(row['old'], row['new']) + row.get('append', '')
            with self.subTest(actor=row['id']):
                self.refused(source, row['expected_code_forecast'])

    def test_scalar_inference_keeps_entry_api_and_exact_owner_contract(self):
        source = self.source.replace('convert_bundle(take raw:Raw,tag:Meta,flow:Flow,gate:Wide)',
                                     'convert_bundle(take raw:Raw,tag,flow,gate)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = model.functions['convert_bundle']
            self.assertEqual([ty for _, ty in fn['parameters']],
                             ['Raw', 'Meta', 'Flow', 'Wide'])

    def test_no_copy_expression_return_or_unsettled_output(self):
        self.refused(self.source.replace('return consume(tagged);',
                                        'alias := tagged; return consume(alias);'), 'S_RESOURCE')
        self.refused(self.source.replace('return tagged;', 'return Tagged(child,stamp,ready,tag);'),
                     'S_RESOURCE')
        self.refused(self.source.replace('return consume(tagged);', 'return Err(0);'), 'S_RESOURCE')

    def test_edit_view_wrapped_results_and_multiple_owners_stay_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('convert_bundle(take raw:', f'convert_bundle({mode} raw:'),
                         'S_RESOURCE')
        self.refused(self.source.replace('gate:Wide)->Tagged {', 'gate:Wide)->Result[Tagged,Code] {'),
                     'S_UNSUPPORTED')
        self.refused(self.source.replace('convert_bundle(take raw:Raw,',
                                        'convert_bundle(take raw:Raw,take extra:Raw,'), 'S_RESOURCE')

    def test_admitted_routing_fault_keeps_api_without_scoring_behavior(self):
        row = self.packet['admitted_fault']
        self.assertEqual(self.source.count(row['old']), 1)
        source = self.source.replace(row['old'], row['new'])
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))

    def test_both_emitters_keep_distinct_typed_products(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for core, mapping in emitted(model):
                for name, fields in [('Raw', 3), ('Tagged', 4)]:
                    self.assertIn('private resource ' + product(model, name)['coreName'] + ' ', core)
                    self.assertRegex(core, rf'(?m)^\s*pack \w+(?: \w+){{{fields}}}$')
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
