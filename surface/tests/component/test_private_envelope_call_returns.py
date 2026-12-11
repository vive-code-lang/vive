"""Checked private returned calls and chains; runtime histories stay separate."""
import json
import unittest

from surface.tests.fixtures.sources import load_fixture
from surface.tests.fixtures.variant_results import ROOT, VariantResultCase
from surface.tests.native import Diagnostic, export

PACKET = ROOT/'surface/tests/modules/private-envelope-call-returns'
sources = load_fixture('private_envelope_call_return_sources', PACKET / 'sources.py')


class PrivateEnvelopeCallReturns(VariantResultCase):
    def test_direct_and_chain_calls_keep_exact_private_signature_and_scalar_exports(self):
        apis = {}
        for treatment in ('control','candidate'):
            with self.subTest(treatment=treatment):
                checked = self.checked(sources.source(ROOT,treatment))
                for entry in ('receive_direct','receive_chain'):
                    api = checked.api(entry)
                    apis[treatment,entry] = api
                    self.assertNotIn('resources',api)
                    self.assertNotIn('sums',api)
                    self.assertEqual([n for n,_ in checked.functions[entry]['parameters']],
                                     ['mode','number','leaf_gate','wrapper_gate','caller_gate'])
                    for calls in ('inline','shared'):
                        with self.subTest(entry=entry,calls=calls):
                            core,mappings = export(checked,entry,calls=calls)
                            self.assertTrue(core)
                            self.assertTrue(mappings)
                for name in ('stage_middle','stage_outer'):
                    fn = checked.functions[name]
                    self.assertEqual(fn['parameters'][0],['held',fn['result']])
                    self.assertEqual(fn['result'].split('.')[-1],'Delivery')
                    self.assertEqual(fn['access'],{'held':'take'})
                    self.assertEqual(checked.observation['owner_types'][fn['result']],'Delivery')
                    for calls in ('inline','shared'):
                        with self.assertRaises(Diagnostic) as caught:
                            export(checked,name,calls=calls)
                        self.assertIn(caught.exception.code,('S_VISIBILITY','S_ENTRY'))
        for entry in ('receive_direct','receive_chain'):
            self.assertEqual(apis['control',entry],apis['candidate',entry])

    def test_calls_require_matching_arity_types_and_live_actuals(self):
        original = sources.source(ROOT,'candidate')
        for row in json.loads((PACKET/'NEIGHBORS.json').read_text())['rows']:
            old,new = row['replace']
            self.assertEqual(original.count(old),1,row['id'])
            source = original.replace(old,new,1)+row.get('append','')
            with self.subTest(case=row['id']):
                if row['id'] in {'alias-actual', 'recursive', 'mutual-recursive'}:
                    self.checked(source)
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(source)
                if row['id'] == 'two-take-carriers':
                    self.assertEqual(caught.exception.code, 'S_ARITY')
                else:
                    self.assertIn(caught.exception.code,
                        ('S_RESOURCE','S_UNSUPPORTED','S_INFERENCE','S_VISIBILITY','S_TYPE','S_SIGNATURE'))


if __name__ == '__main__':
    unittest.main()
