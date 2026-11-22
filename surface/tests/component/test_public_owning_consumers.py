"""Public Source-only policy reuse keeps closed types and provider authority."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component.test_consuming_variant_source import HERE, interface
from surface.tools import context

ROOT=Path(__file__).resolve().parents[3]
PACKET=ROOT/'surface/tests/modules/public-owning-consumers'
spec=importlib.util.spec_from_file_location('public_consumer_sources',PACKET/'sources.py')
sources=importlib.util.module_from_spec(spec);spec.loader.exec_module(sources)
CASES=json.loads((PACKET/'CASES.json').read_text())


class PublicOwningConsumers(unittest.TestCase):
    @contextmanager
    def checked(self,treatment='candidate',client='a',policy=False,mutation=None):
        with tempfile.TemporaryDirectory() as directory:
            work=Path(directory)/'graph'
            entry=sources.materialize(work,repo=ROOT,treatment=treatment,client=client)
            if mutation:
                for key,name in [('policy','writer_policy.vive'),('client',entry.name),('contract','writer_contract.vive')]:
                    path=work/name;text=path.read_text()
                    if key+'_replace' in mutation:
                        old,new=mutation[key+'_replace'];self.assertEqual(text.count(old),1)
                        text=text.replace(old,new,1)
                    text+=mutation.get(key+'_append','');path.write_text(text)
            provider=Provider.for_source(HERE/'provider.vive',interface())
            yield load(work/'writer_policy.vive' if policy else entry,provider)

    def test_both_clients_keep_exact_scalar_apis_and_imported_call_identity(self):
        for treatment in ('control','candidate'):
            for client in ('a','b'):
                with self.subTest(treatment=treatment,client=client),self.checked(treatment,client) as checked:
                    expected=CASES['client_api'][client]
                    api=checked.api('run')
                    for key in ('module','profile','functions','domains'):
                        self.assertEqual(api[key],expected[key])
                    self.assertEqual(checked.functions['writer_policy.finish']['access'],
                                     {'report' if treatment=='candidate' else 'dirty':'take'})
                    for mode in ('inline','shared'):
                        core,mappings=export(checked,'run',calls=mode)
                        self.assertTrue(core);self.assertTrue(mappings)

    def test_public_policy_closes_exact_resource_and_stored_sum_schemas(self):
        for treatment in ('control','candidate'):
            with self.subTest(treatment=treatment),self.checked(treatment,policy=True) as checked:
                api=checked.api('finish');expected=CASES['policy_api'][treatment]
                for key in ('module','profile','functions','domains'):
                    self.assertEqual(api[key],expected[key])
                self.assertEqual(set(api.get('resources',[])),set(expected['resources']))
                self.assertEqual(api.get('sums',{}),expected['sums'])
                for key in expected['forbidden_api_keys']:self.assertNotIn(key,api)
                for name in expected['forbidden_api_types']:self.assertNotIn(name,str(api))
                for mode in ('inline','shared'):
                    with self.assertRaises(Diagnostic) as caught:export(checked,'finish',calls=mode)
                    self.assertEqual(caught.exception.code,'S_ENTRY')

    def test_imported_public_policy_preserves_declaring_finalizers(self):
        with self.checked() as checked:
            details=context.describe(checked,'writer_policy.finish',dependencies=True)
            for resource,finalizer in CASES['context_finalizers'].items():
                self.assertEqual(details['resources'][resource]['trap_finalizer'],finalizer)
            self.assertEqual(checked.observation['owner_types']['writer_contract.WriteState'],'WriteState')

    def test_public_visibility_does_not_grant_modes_inference_or_authority(self):
        expected={
            'private-exposed-guard':('S_VISIBILITY',),
            'no-take':('S_UNSUPPORTED','S_RESOURCE'),
            'inferred-carrier':('S_SIGNATURE','S_RESOURCE'),
            'additional-carrier':('S_RESOURCE',),
            'foreign-provider-rebinding':('S_VISIBILITY',),
            'private-finalizer-call':('S_VISIBILITY',),
            'same-layout-wrong-nominal':('S_TYPE',),
            'omit-policy-guard-conversion':('S_TYPE',),
        }
        for row in json.loads((PACKET/'NEGATIVES.json').read_text())['rows']:
            if row['id']=='native-owning-entry':continue
            with self.subTest(case=row['id']):
                if row['id'] in {'additional-owner','owning-input-alias'}:
                    with self.checked(mutation=row):
                        pass
                    continue
                with self.assertRaises(Diagnostic) as caught, self.checked(mutation=row):
                    pass
                self.assertIn(caught.exception.code,expected[row['id']],str(caught.exception))


if __name__=='__main__':unittest.main()
