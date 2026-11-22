"""Public stored-nominal returned calls: admission, closure and real Core checks."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/modules/public-envelope-call-returns'
PROVIDER = ROOT/'surface/tests/resources/buffered-writer/uncertainty/provider.vive'


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


sources = module('public_envelope_call_sources', PACKET/'sources.py')
CASES = json.loads((PACKET/'CASES.json').read_text())
NEGATIVES = json.loads((PACKET/'NEGATIVES.json').read_text())['rows']


class PublicEnvelopeCallReturns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', PROVIDER],
                                capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+result.stderr)
        cls.interface = json.loads(result.stdout)['interface']

    @contextmanager
    def checked(self, treatment='candidate', client='a', *, caller='public',
                target='imported', chain=False, forward_root=False, row=None):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)/'graph'
            if row is None:
                entry = sources.materialize(graph, repo=ROOT, treatment=treatment, client=client,
                                            caller=caller, target=target, chain=chain)
            else:
                entry = sources.materialize_neighbor(graph, repo=ROOT, row=row)
            provider = Provider.for_source(PROVIDER, self.interface, output_directory=graph)
            yield load(graph/'writer_forward.vive' if forward_root else entry, provider), graph

    def core_admits(self, core, graph, label):
        target = graph/(label+'.vive')
        target.write_text(core)
        result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', target],
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0,
                         'Core actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_four_source_profiles_keep_scalar_client_apis_and_admitted_core(self):
        for profile in CASES['source_profiles']:
            for treatment in ('control', 'candidate'):
                for client in ('a', 'b'):
                    with self.subTest(profile=profile, treatment=treatment, client=client), \
                            self.checked(treatment, client, **profile) as (checked, graph):
                        api = checked.api('run')
                        expected = CASES['client_api'][client]
                        for key in ('module', 'profile', 'functions', 'domains'):
                            self.assertEqual(api[key], expected[key])
                        for key in expected['absent']:
                            self.assertNotIn(key, api)
                        for key in expected['function_absent']:
                            self.assertNotIn(key, api['functions']['run'])
                        name = 'forward' if profile['caller']=='private' else 'writer_forward.forward'
                        fn = checked.functions[name]
                        self.assertEqual(fn['parameters'][0], ['held', 'writer_contract.WriteState'])
                        self.assertEqual(fn['result'], 'writer_contract.WriteState')
                        self.assertEqual(fn['access'], {'held':'take'})
                        self.assertEqual(checked.observation['owner_types'][fn['result']], 'WriteState')
                        if profile['caller']=='private':
                            self.assertFalse(fn['public'])
                            self.assertNotIn('forward', api['functions'])
                        for mode in ('inline', 'shared'):
                            core, mappings = export(checked, 'run', calls=mode)
                            self.assertTrue(mappings)
                            self.core_admits(core, graph, mode)

    def test_public_wrapper_api_is_closed_source_only_and_native_entry_refuses(self):
        expected = CASES['public_forward_api']
        for treatment in ('control', 'candidate'):
            for target in ('local', 'imported'):
                with self.subTest(treatment=treatment, target=target), \
                        self.checked(treatment, target=target, forward_root=True) as (checked, _):
                    api = checked.api('forward')
                    for key in ('module', 'profile', 'functions', 'domains', 'sums'):
                        self.assertEqual(api[key], expected[key])
                    self.assertEqual(set(api['resources']), set(expected['resources']))
                    for key in expected['forbidden_api_keys']:
                        self.assertNotIn(key, api)
                    for name in expected['forbidden_api_types']:
                        self.assertNotIn(name, json.dumps(api))
                    for mode in CASES['native_owning_entry']['modes']:
                        with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                            export(checked, 'forward', calls=mode)
                        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_returned_call_chain_does_not_require_a_leaf_callee(self):
        for caller in ('private', 'public'):
            with self.subTest(caller=caller), \
                    self.checked(caller=caller, target='local', chain=True) as (checked, graph):
                leaf = 'leaf' if caller=='private' else 'writer_forward.leaf'
                self.assertEqual(checked.functions[leaf]['result'], 'writer_contract.WriteState')
                self.assertEqual(checked.functions[leaf]['access'], {'held':'take'})
                for mode in ('inline', 'shared'):
                    core, mappings = export(checked, 'run', calls=mode)
                    self.assertTrue(mappings)
                    self.core_admits(core, graph, 'chain-'+mode)

    def test_defining_finalizers_and_private_native_boundary_remain(self):
        for profile in CASES['source_profiles']:
            with self.subTest(profile=profile), self.checked(**profile) as (checked, _):
                name = 'forward' if profile['caller']=='private' else 'writer_forward.forward'
                details = context.describe(checked, name, dependencies=True)
                self.assertEqual(details['functions'][name]['result'], 'writer_contract.WriteState')
                for resource, finalizer in CASES['context_finalizers'].items():
                    self.assertEqual(details['resources'][resource]['trap_finalizer'], finalizer)
                if profile['caller']=='private':
                    for mode in ('inline', 'shared'):
                        with self.assertRaises(Diagnostic) as caught:
                            export(checked, name, calls=mode)
                        # Private visibility interception is not public owning-ABI evidence.
                        self.assertIn(caught.exception.code, ('S_VISIBILITY', 'S_ENTRY'))

    def test_recursive_calls_and_renames_preserve_public_access_modes(self):
        categories = {
            'private-imported-callee': ('S_VISIBILITY',),
            'private-local-callee-import': ('S_VISIBILITY',),
            'private-public-signature-type': ('S_VISIBILITY',),
            'missing-take': ('S_RESOURCE', 'S_UNSUPPORTED'),
            'edit-not-take': ('S_RESOURCE', 'S_UNSUPPORTED'),
            'consumed-formal': ('S_RESOURCE', 'S_UNSUPPORTED'),
            'same-layout-nonexact': ('S_TYPE',),
            'provider-rebinding': ('S_VISIBILITY',),
        }
        accepts = {'alias-not-original-formal', 'recursive', 'mutual-recursive', 'second-owner'}
        self.assertEqual(set(categories) | accepts, {row['id'] for row in NEGATIVES})
        for row in NEGATIVES:
            with self.subTest(case=row['id']):
                if row['id'] in accepts:
                    with self.checked(row=row):
                        pass
                    continue
                with self.assertRaises(Diagnostic) as caught, self.checked(row=row):
                    pass
                self.assertIn(caught.exception.code, categories[row['id']], str(caught.exception))

    def test_public_wrapper_still_cannot_expose_private_delivery(self):
        packet = ROOT/'surface/tests/modules/private-envelope-returns'
        private = module('private_envelope_public_refusal', packet/'sources.py')
        rows = json.loads((packet/'NEIGHBORS.json').read_text())['rows']
        row = next(r for r in rows if r['id']=='public-return-helper')
        text = sources.replace_once(private.source(ROOT, 'candidate'), *row['replace'])
        provider = ROOT/'surface/tests/libraries/variant-results/provider.vive'
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', provider],
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)
        library = Provider.for_source(provider, json.loads(result.stdout)['interface'])
        with self.assertRaises(Diagnostic) as caught:
            check(text, library, source_profile='readonly-bytes')
        self.assertIn(caught.exception.code, ('S_VISIBILITY', 'S_UNSUPPORTED'))


if __name__ == '__main__':
    unittest.main()
