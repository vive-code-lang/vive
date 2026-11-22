"""Source-only fresh owning propagation; frozen literal histories run separately."""
from pathlib import Path
import json
import unittest

from surface.tests.native import Diagnostic
from surface.tests.owned_wrapper_cases import WrapperCase, at, carrier, emitted, expression_types, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-propagation'


class OwnedResultPropagation(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def setUp(self):
        super().setUp()
        self.adoptions = json.loads((PACKET / 'ADOPTIONS.json').read_text())['controls']

    def test_fresh_propagation_selects_one_typed_owner(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            types = expression_types(model, 'run')
            snippet = 'bundle := make(n,flag,policy,0)?'
            self.assertEqual(types[at(self.source, snippet, 'make')], {'Result': ['Bundle', 'Code']})
            self.assertEqual(types[at(self.source, snippet, '?')], 'Bundle')
            self.assertEqual(types[at(self.source, 'return consume(bundle)', 'bundle')], 'Bundle')
            for core, mapping in emitted(model):
                carrier(core, product(model)['coreName'])
                self.assertTrue(mapping)
            self.assert_entry(model)

    def test_frozen_misuse_forecasts(self):
        for row in self.packet['static_controls']:
            with self.subTest(actor=row['id']):
                self.assertEqual(self.source.count(row['old']),1)
                source = self.source.replace(row['old'],row['new'])+row.get('append','')
                if row['id'] in {'stored-carrier-propagation-not-selected', 'nested-propagation-not-selected'}:
                    for core, _ in emitted(self.checked(source)):
                        self.assertIn('match ', core)
                else:
                    self.refused(source, self.adoptions.get(row['id'], {}).get('actual', row['expected_code_forecast']))

    def test_loop_propagation_can_transfer_its_owner(self):
        self.checked(self.source.replace('    bundle := make(n,flag,policy,0)?;',
                     '    while flag { bundle := make(n,flag,policy,0)?; done := consume(bundle); }\n    bundle := make(n,flag,policy,0)?;'))

    def test_early_error_cannot_abandon_an_unrelated_taken_owner(self):
        source = self.source + """
refuse(n:Wide)->Result[Bundle,Code] { return Err(0); }
leak(take child:Numbers)->Result[Wide,Code] {
    bundle := refuse(0)?;
    closed := release(child);
    return consume(bundle);
}
"""
        for direct in (False, True):
            with self.subTest(direct=direct), self.assertRaises(Diagnostic) as caught:
                self.checked(source, direct)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('propagation can abandon a live owner', str(caught.exception))
