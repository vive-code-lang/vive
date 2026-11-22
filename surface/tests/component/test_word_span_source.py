"""Candidate Source admission over frozen programs; Core admission is separate."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load, request

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT/'surface/tests/libraries/word-spans'
CONTRACT = json.loads((HERE/'source-cases.json').read_text())
HELPER_ADOPTION = json.loads((HERE/'helpers/ADOPTION.json').read_text())
HELPER_APIS = json.loads((HERE/'helpers/APIS.json').read_text())
INTERFACE = json.loads(gzip.decompress((ROOT/'docs/research/results/readonly-word-spans/core.json.gz').read_bytes()))['declarations']
BASELINE = json.loads(gzip.decompress((ROOT/'docs/research/results/readonly-word-spans/source-baseline.json.gz').read_bytes()))


class WordSpanSource(unittest.TestCase):
    def prepare(self, case, directory, normal=True, unused_provider=False):
        for name, text in case['files'].items():
            path = directory/name; path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
        library = None
        if case['provider'] or unused_provider:
            interface = deepcopy(INTERFACE)
            provider = HERE/'provider.vive'
            if 'provider_src' in case:
                provider = directory/'core-provider.vive'; provider.write_text(case['provider_src'])
                proc = deepcopy(next(p for p in interface['procedures'] if p['name'] == 'read_at'))
                proc['formals'][0]['ty'] = {'kind':'bytes' if ':bytes' in case['provider_src'] else 'word'}
                interface = dict(nominals=[], procedures=[proc])
            library = (Provider.for_source(provider, interface, directory) if normal else
                       Provider(provider, interface, directory, experimental_word_outcomes=True, experimental_byte_views=True))
        return load(directory/'source.vive', library,
                    source_profile='readonly-bytes' if normal else 'control')

    def test_frozen_candidate_admission_and_selected_profiles(self):
        for case in CONTRACT['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                if case['id'] == HELPER_ADOPTION['original_case']['id']:
                    # Preserve the old rejected packet; this is explicit later adoption.
                    self.assertEqual(case, HELPER_ADOPTION['original_case'])
                    checked = self.prepare(case, directory)
                    self.assertEqual(checked.api(case['entry']), HELPER_APIS['control_entries']['historical'])
                    continue
                if case['id'] in {'two-word-roots','mixed-root-parameters','mixed-disjoint-public-entries','mixed-disjoint-select-byte-entry','mixed-unreachable-helper','mixed-imported-unreachable-helper'}:
                    self.prepare(case, directory)
                    continue
                if case['candidate']['status'] == 'rejected':
                    with self.assertRaises(Diagnostic) as caught:
                        self.prepare(case, directory)
                    if 'code' in case['candidate']:
                        local_errors = {'mixed-unused-prototype': 'S_LIBRARY', 'resource-mixture': 'S_LIBRARY',
                                        'infer-private-view-type': 'S_INFERENCE'}
                        code = local_errors.get(case['id'], case['candidate']['code'])
                        self.assertEqual(caught.exception.code, code)
                    continue
                checked = self.prepare(case, directory)
                self.assertEqual(checked.api(case['entry'])['profile'], case['expected_profile'])
                self.assertEqual(request('check', **checked.fields)['profile'],
                                 case.get('expected_check_profile', case['expected_profile']))

    def test_admitted_source_has_both_emission_request_paths(self):
        for case in CONTRACT['cases']:
            adopted_helper = case['id'] == HELPER_ADOPTION['original_case']['id']
            if case['candidate']['status'] != 'checked' and not adopted_helper:
                continue
            if adopted_helper:
                self.assertEqual(case, HELPER_ADOPTION['original_case'])
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                checked = self.prepare(case, Path(temporary))
                for strategy in ('inline', 'shared'):
                    core, mapping = export(checked, case['entry'], calls=strategy)
                    self.assertTrue(core); self.assertTrue(mapping)
                    expected_profile = HELPER_ADOPTION['adoption']['profile'] if adopted_helper else case['expected_profile']
                    if expected_profile == 'scalar-0-readonly-words':
                        self.assertIn(':span', core)
                        self.assertNotIn(':bytes', core.split('proc surface_export', 1)[-1])

    def test_raw_internal_refusals_keep_their_original_codes(self):
        original = {r['id']: r['code'] for r in BASELINE['raw_controls']}
        for case in CONTRACT['cases']:
            if case['id'] not in original:
                continue
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as temporary:
                with self.assertRaises(Diagnostic) as caught:
                    self.prepare(case, Path(temporary), normal=False)
                self.assertEqual(caught.exception.code, original[case['id']])

    def test_old_nominal_scalar_and_byte_api_fingerprints_are_preserved(self):
        original = {r['id']: r for r in BASELINE['cases']}
        for case in CONTRACT['cases']:
            if not case.get('preserve_api_from_baseline'):
                continue
            for provider in (False, True):
                label = case['id']+('-unused-provider' if provider else '')
                with self.subTest(case=label), tempfile.TemporaryDirectory() as temporary:
                    checked = self.prepare(case, Path(temporary), unused_provider=provider)
                    self.assertEqual(checked.api(case['entry']), original[label]['api'])


if __name__ == '__main__':
    unittest.main()
