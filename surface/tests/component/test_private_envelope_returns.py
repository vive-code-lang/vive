"""Private exact envelope returns; independent runtime replay is separate."""
import json
import subprocess
import unittest

from surface.tests.native import Diagnostic, Provider, check, export
from surface.tests.component.test_optional_owning_consumers import ROOT, PROVIDER, module

PACKET = ROOT/'surface/tests/modules/private-envelope-returns'
sources = module('private_envelope_return_sources', PACKET/'sources.py')


class PrivateEnvelopeReturns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations','--snapshot',PROVIDER],
                                capture_output=True,text=True,check=True)
        cls.provider = Provider.for_source(PROVIDER,json.loads(result.stdout)['interface'])

    def checked(self, source):
        # Preserve authored root text for subsequent API and both emit requests.
        return check(source,self.provider,source_profile='readonly-bytes')

    def test_original_control_and_exact_candidate_keep_scalar_exports(self):
        apis = []
        for treatment in ('control','candidate'):
            with self.subTest(treatment=treatment):
                checked = self.checked(sources.source(ROOT,treatment))
                apis.append(checked.api('receive'))
                self.assertNotIn('resources',apis[-1])
                self.assertNotIn('sums',apis[-1])
                for mode in ('inline','shared'):
                    with self.subTest(calls=mode):
                        core,mappings = export(checked,'receive',calls=mode)
                        self.assertTrue(core)
                        self.assertTrue(mappings)
        self.assertEqual(apis[0],apis[1])

    def test_private_signature_preserves_exact_mapped_input_result(self):
        checked = self.checked(sources.source(ROOT,'candidate'))
        fn = checked.functions['relay_delivery']
        self.assertEqual([name for name,_ in fn['parameters']],['held','gate'])
        self.assertEqual(fn['parameters'][0][1],fn['result'])
        self.assertEqual(fn['result'].split('.')[-1],'Delivery')
        self.assertEqual(fn['access'],{'held':'take'})
        self.assertEqual(checked.observation['owner_types'][fn['result']],'Delivery')
        for mode in ('inline','shared'):
            with self.subTest(calls=mode):
                with self.assertRaises(Diagnostic) as caught:
                    export(checked,'relay_delivery',calls=mode)
                # A private-visibility interception is limited evidence, not a
                # public owning-entry test or native ABI permission.
                self.assertIn(caught.exception.code,('S_VISIBILITY','S_ENTRY'))

    def test_frozen_neighbor_refusals_remain_outside_this_profile(self):
        original = sources.source(ROOT,'candidate')
        for row in json.loads((PACKET/'NEIGHBORS.json').read_text())['rows']:
            source = original
            if 'replace' in row:
                old,new = row['replace']
                self.assertEqual(source.count(old),1,row['id'])
                source = source.replace(old,new,1)
            source += row.get('append','')
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    self.checked(source)
                self.assertIn(caught.exception.code,
                    ('S_RESOURCE','S_UNSUPPORTED','S_INFERENCE','S_VISIBILITY','S_TYPE','S_SIGNATURE'))


if __name__ == '__main__':
    unittest.main()
