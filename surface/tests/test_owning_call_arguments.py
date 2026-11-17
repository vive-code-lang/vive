"""Nested stored call actuals: admission and checked Core, not runtime oracles."""
from contextlib import contextmanager
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load

ROOT = Path(__file__).resolve().parents[2]
PACKET = ROOT/'surface/tests/modules/owning-call-arguments'
PROVIDER = ROOT/'surface/tests/resources/buffered-writer/uncertainty/provider.vive'
spec = importlib.util.spec_from_file_location('owning_call_argument_sources', PACKET/'sources.py')
sources = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sources)
NEGATIVES = json.loads((PACKET/'NEGATIVES.json').read_text())['rows']
PUBLIC = json.loads((ROOT/'surface/tests/modules/public-envelope-returns/CASES.json').read_text())


class OwningCallArguments(unittest.TestCase):
    @staticmethod
    def provider_interface(path):
        # Actual checked declaration projection; no synthetic interface/build.
        result = subprocess.run([ROOT/'core/.lake/build/bin/declarations', '--snapshot', path],
                                capture_output=True, text=True, timeout=120)
        if result.returncode != 0:
            raise RuntimeError('declarations actual exit '+str(result.returncode)+'\n'+
                               result.stdout+result.stderr)
        return json.loads(result.stdout)['interface']

    @classmethod
    def setUpClass(cls):
        cls.interface = cls.provider_interface(PROVIDER)
        # Reference trace stub only. Native retained-host traces are a separate
        # independent runtime gate, not inferred from this admission test.
        cls.trace_directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.trace_directory.cleanup)
        cls.trace_provider = Path(cls.trace_directory.name)/'provider.vive'
        cls.trace_provider.write_text(PROVIDER.read_text()+'\n'+
                                      (PACKET/'trace/reference.vive').read_text())
        cls.trace_interface = cls.provider_interface(cls.trace_provider)

    @contextmanager
    def checked(self, treatment='candidate', client='a', *, chain=False, row=None, trace=False):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory)/'graph'
            if trace:
                entry = sources.materialize_trace(graph, repo=ROOT, treatment=treatment)
                provider = Provider.for_source(self.trace_provider, self.trace_interface,
                                               output_directory=graph)
            else:
                entry = (sources.materialize_neighbor(graph, repo=ROOT, row=row)
                         if row is not None else sources.materialize(
                             graph, repo=ROOT, treatment=treatment, client=client, chain=chain))
                provider = Provider.for_source(PROVIDER, self.interface, output_directory=graph)
            # Preserve authored path, source bytes, sibling modules and actual
            # provider projection for every inspect/API/export request.
            yield load(entry, provider, source=entry.read_text()), graph

    def core_admits(self, checked, graph, entry, label):
        for calls in ('inline', 'shared'):
            with self.subTest(calls=calls):
                core, mappings = export(checked, entry, calls=calls)
                self.assertTrue(mappings)
                target = graph/(label+'-'+calls+'.vive')
                target.write_text(core)
                result = subprocess.run([ROOT/'core/.lake/build/bin/vive', 'check', target],
                                        capture_output=True, text=True, timeout=120)
                self.assertEqual(result.returncode, 0,
                                 'Core actual exit '+str(result.returncode)+'\n'+
                                 result.stdout+result.stderr)

    def test_explicit_binding_and_nested_actuals_keep_both_scalar_client_apis(self):
        apis = {}
        for treatment in ('control', 'candidate'):
            for client in ('a', 'b'):
                with self.subTest(treatment=treatment, client=client), \
                        self.checked(treatment, client) as (checked, graph):
                    api = checked.api('run')
                    apis[treatment, client] = api
                    for key in ('module', 'profile', 'functions', 'domains'):
                        self.assertEqual(api[key], PUBLIC['client_api'][client][key])
                    for key in PUBLIC['client_api'][client]['absent']:
                        self.assertNotIn(key, api)
                    self.assertEqual(checked.observation['owner_types']['writer_contract.WriteState'],
                                     'WriteState')
                    relay = checked.functions['writer_policy.relay']
                    self.assertEqual(relay['result'], 'writer_contract.WriteState')
                    self.assertEqual(relay['access'], {'report':'take'})
                    self.core_admits(checked, graph, 'run', treatment+'-'+client)
        for client in ('a', 'b'):
            self.assertEqual(apis['control', client], apis['candidate', client])

    def test_two_nested_stages_use_the_same_ordinary_call_contract(self):
        apis = []
        for treatment in ('control', 'candidate'):
            with self.subTest(treatment=treatment), \
                    self.checked(treatment, chain=True) as (checked, graph):
                apis.append(checked.api('run'))
                self.core_admits(checked, graph, 'run', 'chain-'+treatment)
        self.assertEqual(apis[0], apis[1])

    def test_frozen_old_use_duplicate_nominal_and_mode_neighbors_refuse(self):
        # These are semantic refusals, not predictions of exact diagnostic
        # precedence at this still-prospective source/temporary profile.
        semantic_codes = ('S_RESOURCE', 'S_TYPE', 'S_UNSUPPORTED', 'S_SCOPE',
                          'S_VISIBILITY', 'S_SIGNATURE', 'S_INFERENCE')
        self.assertEqual({row['id'] for row in NEGATIVES}, {
            'old-use-after-transfer', 'old-use-in-later-actual',
            'duplicate-take-signature', 'same-layout-nonexact',
            'missing-take', 'edit-mode-return', 'unsupported-split-result'})
        for row in NEGATIVES:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(row=row):
                    pass
            self.assertIn(caught.exception.code, semantic_codes, str(caught.exception))

    def test_ordering_trace_sources_admit_without_claiming_observed_order(self):
        apis = []
        for treatment in ('control', 'candidate'):
            with self.subTest(treatment=treatment), \
                    self.checked(treatment, trace=True) as (checked, graph):
                api = checked.api('trace_run')
                apis.append(api)
                self.assertEqual([name for name, _ in api['functions']['trace_run']['parameters']],
                                 ['left', 'inner', 'right'])
                self.assertEqual(checked.functions['ordered']['access'], {'held':'take'})
                self.assertEqual(checked.functions['traced_relay']['result'],
                                 'writer_contract.WriteState')
                self.core_admits(checked, graph, 'trace_run', 'trace-'+treatment)
        self.assertEqual(apis[0], apis[1])
        # No C-text counts/labels masquerade as cleanup or order evidence.
        # Runtime must compare full actor/publication and retained trace list.


if __name__ == '__main__':
    unittest.main()
