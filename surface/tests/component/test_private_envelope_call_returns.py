"""Checked private returned calls and chains; runtime histories stay separate."""
import json
import subprocess
import unittest

from surface.tests.native import Diagnostic, Provider, check, export
from surface.tests.component.test_optional_owning_consumers import ROOT, PROVIDER, module

PACKET = ROOT/'surface/tests/modules/private-envelope-call-returns'
sources = module('private_envelope_call_return_sources',PACKET/'sources.py')


class PrivateEnvelopeCallReturns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',PROVIDER],
                                capture_output=True,text=True,check=True)
        cls.provider = Provider.for_source(PROVIDER,json.loads(result.stdout)['interface'])

    def checked(self, source):
        return check(source,self.provider,source_profile='readonly-bytes')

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

    def test_frozen_neighbors_and_existing_cycle_refusals(self):
        original = sources.source(ROOT,'candidate')
        for row in json.loads((PACKET/'NEIGHBORS.json').read_text())['rows']:
            old,new = row['replace']
            self.assertEqual(original.count(old),1,row['id'])
            source = original.replace(old,new,1)+row.get('append','')
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(source)
                if row['id'] in ('recursive','mutual-recursive'):
                    self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
                else:
                    self.assertIn(caught.exception.code,
                        ('S_RESOURCE','S_UNSUPPORTED','S_INFERENCE','S_VISIBILITY','S_TYPE','S_SIGNATURE'))

    def test_existing_global_call_depth_budget_is_not_a_new_chain_profile(self):
        self.checked(sources.depth_source(ROOT,10))
        with self.assertRaises(Diagnostic) as caught:
            self.checked(sources.depth_source(ROOT,11))
        self.assertEqual(caught.exception.code,'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
