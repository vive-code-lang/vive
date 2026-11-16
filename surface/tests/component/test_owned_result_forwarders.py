"""Source-only carrier transfer controls; literal runtime histories are separate."""
from pathlib import Path
import unittest

from surface.tests.owned_wrapper_cases import WrapperCase, at, carrier, emitted, expression_types, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-forwarders'


class OwnedResultForwarders(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_exact_named_input_return_is_a_single_owned_transfer(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            fn = model.functions['relay']
            self.assertEqual(fn['result'], {'Result': ['Bundle', 'Code']})
            self.assertEqual(fn['parameters'][0], ['pending', fn['result']])
            self.assertEqual(fn['access']['pending'], 'take')
            types = expression_types(model, 'relay')
            self.assertEqual(types[at(self.source, 'return pending;', 'pending')], fn['result'])
            for core, mapping in emitted(model):
                carrier(core, product(model)['coreName'])
                self.assertTrue(mapping)
            self.assert_entry(model)

    def test_frozen_forwarding_misuse_recipes(self):
        for row in self.packet['static_controls']:
            with self.subTest(actor=row['id']):
                self.assertEqual(self.source.count(row['old']), 1)
                self.refused(self.source.replace(row['old'], row['new']) + row.get('append', ''),
                             row['expected_code_forecast'])

    def test_forwarder_cannot_return_a_call_or_rebuild_its_carrier(self):
        self.refused(self.source.replace('    return pending;',
                     '    return relay(pending,flow,gate);'), 'S_RESOURCE')
        self.refused(self.source.replace('    return pending;',
                     '    return Err(0);'), 'S_RESOURCE')

    def test_scalar_extra_inference_preserves_exact_carrier(self):
        source = self.source.replace('flow:Flow,gate:Wide)->Result[Bundle,Code]',
                                     'flow,gate)->Result[Bundle,Code]')
        for direct in (False, True):
            model = self.checked(source, direct)
            self.assertEqual([ty for _, ty in model.functions['relay']['parameters'][1:]],
                             ['Flow', 'Wide'])
