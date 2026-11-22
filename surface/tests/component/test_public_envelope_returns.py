"""Public-nominal formal returns keep closure, custody and visibility distinct."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT/'surface/tests/modules/public-envelope-returns'
PROVIDER = ROOT/'surface/tests/resources/buffered-writer/uncertainty/provider.vive'
spec = importlib.util.spec_from_file_location('public_envelope_return_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)
CASES = json.loads((PACKET/'CASES.json').read_text())
NEGATIVES = json.loads((PACKET/'NEGATIVES.json').read_text())['rows']


class PublicEnvelopeReturns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Use the actual prebuilt declaration reader, never a synthetic interface
        # or an implicit compiler/dependency build.
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', PROVIDER],
                                capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+result.stderr)
        cls.provider = Provider.for_source(PROVIDER, json.loads(result.stdout)['interface'])

    @contextmanager
    def checked(self, treatment='candidate', client='a', *, policy=False, row=None,
                local=False, import_private=False):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)/'graph'
            if local:
                entry = sources.materialize_local(graph, repo=ROOT, import_private=import_private)
            elif row is not None:
                entry = sources.materialize_neighbor(graph, repo=ROOT, row=row)
            else:
                entry = sources.materialize(graph, repo=ROOT, treatment=treatment, client=client)
            # Keep all authored files alive through API/context/export requests.
            provider = Provider.for_source(PROVIDER, self.provider.interface, output_directory=graph)
            yield load(graph/'writer_policy.vive' if policy else entry, provider), graph

    def core_admits(self, core, graph, label):
        target = graph/(label+'.vive')
        target.write_text(core)
        result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', target],
                                capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0,
                         'Core actual exit '+str(result.returncode)+'\n'+result.stdout+result.stderr)

    def test_both_importing_clients_preserve_scalar_apis_and_real_core_admission(self):
        for treatment in ('control', 'candidate'):
            for client in ('a', 'b'):
                with self.subTest(treatment=treatment, client=client), \
                        self.checked(treatment, client) as (checked, graph):
                    api = checked.api('run')
                    for key in ('module', 'profile', 'functions', 'domains'):
                        self.assertEqual(api[key], CASES['client_api'][client][key])
                    for key in CASES['client_api'][client]['absent']:
                        self.assertNotIn(key, api)
                    self.assertEqual(checked.observation['owner_types']['writer_contract.WriteState'],
                                     'WriteState')
                    if treatment == 'candidate':
                        relay = checked.functions['writer_policy.relay']
                        self.assertEqual(relay['access'], {'report':'take'})
                        self.assertEqual(relay['result'], 'writer_contract.WriteState')
                    for mode in ('inline', 'shared'):
                        core, mappings = export(checked, 'run', calls=mode)
                        self.assertTrue(mappings)
                        self.core_admits(core, graph, mode)

    def test_selected_public_policy_api_is_closed_and_native_relay_refuses(self):
        for treatment, entry in (('control', 'validate'), ('candidate', 'relay')):
            with self.subTest(treatment=treatment), self.checked(treatment, policy=True) as (checked, _):
                api = checked.api(entry)
                expected = CASES['policy_api'][treatment]
                for key in ('module', 'profile', 'functions', 'domains'):
                    self.assertEqual(api[key], expected[key])
                if treatment == 'candidate':
                    self.assertEqual(set(api.get('resources', [])), set(expected['resources']))
                    self.assertEqual(api.get('sums', {}), expected['sums'])
                    for key in expected['forbidden_api_keys']:
                        self.assertNotIn(key, api)
                    for name in expected['forbidden_api_types']:
                        self.assertNotIn(name, json.dumps(api))
                    for mode in CASES['native_entry']['modes']:
                        with self.subTest(mode=mode), self.assertRaises(Diagnostic) as caught:
                            export(checked, 'relay', calls=mode)
                        self.assertEqual(caught.exception.code, 'S_ENTRY')
                else:
                    for key in expected['absent']:
                        self.assertNotIn(key, api)

    def test_imported_relay_preserves_defining_finalizer_origins(self):
        with self.checked() as (checked, _):
            details = context.describe(checked, 'writer_policy.relay', dependencies=True)
            self.assertEqual(details['functions']['writer_policy.relay']['parameters'],
                [['report', 'writer_contract.WriteState', 'take'], ['gate', 'writer_policy.Guard']])
            self.assertEqual(details['functions']['writer_policy.relay']['result'],
                             'writer_contract.WriteState')
            for resource, finalizer in CASES['context_finalizers'].items():
                self.assertEqual(details['resources'][resource]['trap_finalizer'], finalizer)

    def test_private_client_helper_can_return_imported_public_nominal_locally(self):
        with self.checked(local=True) as (checked, graph):
            relay = checked.functions['local_relay']
            self.assertEqual(relay['parameters'], [['report', 'writer_contract.WriteState']])
            self.assertEqual(relay['result'], 'writer_contract.WriteState')
            self.assertEqual(relay['access'], {'report':'take'})
            self.assertFalse(relay['public'])
            self.assertFalse(any(name.split('.')[-1] == 'local_relay'
                                 for name in checked.api()['functions']))
            details = context.describe(checked, 'local_relay', dependencies=True)
            for resource, finalizer in CASES['context_finalizers'].items():
                self.assertEqual(details['resources'][resource]['trap_finalizer'], finalizer)
            for mode in ('inline', 'shared'):
                core, mappings = export(checked, 'run', calls=mode)
                self.assertTrue(mappings)
                self.core_admits(core, graph, 'local-'+mode)
                with self.assertRaises(Diagnostic) as caught:
                    export(checked, 'local_relay', calls=mode)
                # Private entry interception alone is not public owning-ABI evidence.
                self.assertIn(caught.exception.code, ('S_VISIBILITY', 'S_ENTRY'))

    def test_private_client_helper_is_not_importable(self):
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(local=True, import_private=True):
                pass
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_authority_modes_types_and_unsuperseded_refusals_stay_closed(self):
        categories = {
            'private-exposed-guard': ('S_VISIBILITY',),
            'relay-value-mode': ('S_RESOURCE', 'S_UNSUPPORTED'),
            'relay-inferred-input': ('S_SIGNATURE', 'S_INFERENCE', 'S_UNSUPPORTED', 'S_RESOURCE'),
            'relay-inferred-output': ('S_SIGNATURE', 'S_INFERENCE', 'S_UNSUPPORTED'),
            'post-take-old-reuse': ('S_RESOURCE',),
            'same-layout-wrong-nominal': ('S_TYPE',),
            'omit-policy-conversion': ('S_TYPE',),
            'private-finalizer-call': ('S_VISIBILITY',),
            'foreign-provider-rebinding': ('S_VISIBILITY',),
        }
        accepts = {'relay-two-take'}
        self.assertEqual(set(categories) | accepts | {'public-source-call-return'},
                         {row['id'] for row in NEGATIVES})
        for row in NEGATIVES:
            # S-MODULE-022 separately admits this frozen S020 refusal; retain its bytes.
            if row['id'] == 'public-source-call-return':
                continue
            with self.subTest(case=row['id']):
                if row['id'] in accepts:
                    with self.checked(row=row):
                        pass
                    continue
                with self.assertRaises(Diagnostic) as caught, self.checked(row=row):
                    pass
                self.assertIn(caught.exception.code, categories[row['id']], str(caught.exception))

    def test_historical_public_nominal_call_rows_have_separate_additive_admission(self):
        # Preserve the exact old S020 row and its private mutation. S-MODULE-022
        # deliberately admits both; this does not rewrite the frozen refusal.
        original = next(row for row in NEGATIVES if row['id'] == 'public-source-call-return')
        extra = dict(original, policy_append=sources.replace_once(original['policy_append'],
                            '\npub forwarded(', '\nforwarded('))
        for public, row in ((True, original), (False, extra)):
            with self.subTest(public=public), self.checked(row=row, policy=True) as (checked, _):
                fn = checked.functions['forwarded']
                self.assertEqual(fn['parameters'], [['report', 'writer_contract.WriteState'],
                                                    ['gate', 'writer_policy.Guard']])
                self.assertEqual(fn['result'], 'writer_contract.WriteState')
                self.assertEqual(fn['access'], {'report':'take'})
                self.assertEqual(fn['public'], public)
                for mode in ('inline', 'shared'):
                    with self.assertRaises(Diagnostic) as caught:
                        export(checked, 'forwarded', calls=mode)
                    self.assertIn(caught.exception.code,
                                  ('S_ENTRY',) if public else ('S_VISIBILITY', 'S_ENTRY'))


if __name__ == '__main__':
    unittest.main()
