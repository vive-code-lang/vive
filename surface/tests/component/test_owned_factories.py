"""Raw-owner factory Source checks; synthetic provider, no Core/native execution."""
from pathlib import Path
import unittest

from surface.tests.owned_wrapper_cases import WrapperCase, emitted, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/factories'


class OwnedFactories(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_frozen_source_admits_without_executing_six_histories(self):
        self.assertEqual(len(self.packet['cases']), 6)
        for direct in (False, True):
            model = self.checked(direct=direct)
            factory = model.functions['wrap']
            plan = product(model, factory['result'])
            self.assertEqual(factory['parameters'][0], ['child', plan['ownerNominal']])
            self.assertEqual(factory['access']['child'], 'take')
            self.assertNotIn(factory['result'], model.observation['resources'])
            self.assert_entry(model)

    def test_four_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            source = self.source.replace(row['old'], row['new']) + row.get('append', '')
            with self.subTest(actor=row['id']):
                self.refused(source, row['expected_code_forecast'])

    def test_edit_view_wrapped_results_and_multiple_owners_stay_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('wrap(take child:', f'wrap({mode} child:'), 'S_RESOURCE')
        self.refused(self.source.replace('flow:Flow)->Bundle {', 'flow:Flow)->Result[Bundle,Code] {'),
                     'S_UNSUPPORTED')
        self.refused(self.source.replace('wrap(take child:Numbers,', 'wrap(take child:Numbers,take second:Numbers,'),
                     'S_RESOURCE')
        self.refused(self.source.replace('wrap(take child:Numbers,', 'wrap('), 'S_UNSUPPORTED')

    def test_inference_keeps_scalar_extras_and_rejects_extra_record(self):
        source = self.source.replace('wrap(take child:Numbers,stamp:Wide,ready:Bool,flow:Flow)',
                                     'wrap(take child:Numbers,stamp,ready,flow)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = model.functions['wrap']
            self.assertEqual([ty for _, ty in fn['parameters']],
                             ['Numbers', 'Wide', 'Bool', 'Flow'])
        source = self.source.replace('wrap(take child:Numbers,', 'wrap(take child:Numbers,extra,')
        source = source.replace('wrap(owner,guarded_stamp', 'wrap(owner,Pair(n),guarded_stamp')
        self.refused(source + '\nrecord Pair { value:Wide; }\n', 'S_UNSUPPORTED')

    def test_consumed_child_cannot_escape_or_be_abandoned(self):
        self.refused(self.source.replace('return bundle;', 'return child;'), 'S_TYPE')
        self.refused(self.source.replace('return consume(next);', 'return Err(0);'), 'S_RESOURCE')
        self.refused(self.source.replace('return bundle;', 'return Bundle(child,Meta(stamp),ready);'), 'S_RESOURCE')

    def test_both_emitters_keep_existing_typed_transfer_path(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            core_name = product(model)['coreName']
            for core, mapping in emitted(model):
                self.assertIn('private resource ' + core_name + ' ', core)
                self.assertRegex(core, r'(?m)^\s*pack \w+ \w+ \w+ \w+$')
                self.assertIn('move ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
