"""Candidate Source byte identity is independent of provider selection."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/borrowed-bytes/admission'


def interface():
    def formal(name, kind, entry, ok, err):
        return dict(name=name, ty={'kind': kind}, entry=entry, ok=ok, err=err)
    return dict(nominals=[], procedures=[dict(name='probe', params=[], keyParams=[], orderParams=[], formals=[
        formal('input', 'bytes', True, True, True), formal('first', 'word', True, False, False),
        formal('last', 'word', True, False, False), formal('value', 'word', False, True, True)])])


def resource_interface():
    owner = dict(kind='nominal', name='Bytes', arguments=[])
    def formal(name, kind, entry, ok, err):
        return dict(name=name, ty=kind, entry=entry, ok=ok, err=err)
    return dict(nominals=[dict(name='Bytes', params=[], resource=True, hostOwned=False,
                              constructible=False, fields=[], anchor=None)], procedures=[
        dict(name='acquire', params=[], keyParams=[], orderParams=[], formals=[
            formal('owner', owner, False, True, False), formal('code', {'kind': 'word'}, False, False, True)]),
        dict(name='finish', params=[], keyParams=[], orderParams=[], formals=[
            formal('owner', owner, True, False, False)])])


class ByteSourceProfile(unittest.TestCase):
    def library(self, directory):
        return Provider(HERE.parent / 'window-outcomes/provider.vive', interface(), directory,
                           experimental_word_outcomes=True, source_byte_bindings=True)

    def write(self, directory, files):
        for name, text in files.items():
            path = directory / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return directory / 'source.vive'

    def test_frozen_accepted_sources_and_explicit_fixture_correction(self):
        corpus = json.loads((HERE / 'candidate.json').read_text())
        correction = json.loads((HERE / 'candidate-corrections.json').read_text())
        for row in corpus['accepted']:
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                files = correction['files'] if row['id'] == correction['case'] else row['files']
                source = self.write(directory, files)
                library = self.library(directory) if row['provider'] else None
                checked = load(source, library, source_profile='readonly-bytes')
                self.assertEqual(checked.api(row['entry'])['profile'], row['profile'])
                for core, mapping in (export(checked, row['entry']), export(checked, row['entry'], calls='shared')):
                    self.assertTrue(mapping)
                    self.assertEqual(':bytes' in core, row['profile'] == 'scalar-0-readonly-bytes')

    def test_frozen_refusals_and_explicit_literal_supersession(self):
        corpus = json.loads((HERE / 'candidate.json').read_text())
        adoption = json.loads((HERE.parent / 'syntax/position-adoption.json').read_text())
        superseded = {r['case']: r for r in adoption['superseded_refusals']}
        helper_adoption = json.loads((HERE.parent/'helpers/adoption.json').read_text())
        superseded.update({r['case']: r for r in helper_adoption['superseded_refusals']
                           if r['corpus'].endswith('admission/candidate.json')})
        reborrow = json.loads((ROOT/'surface/tests/libraries/byte-reborrows/ADOPTION.json').read_text())
        for item in reborrow['cases']:
            if item.get('historical_cases') == 'surface/tests/libraries/borrowed-bytes/admission/candidate.json':
                superseded[item['id']] = dict(historical=dict(status='rejected',code=item['historical_code']),
                    profile=item['expected_profile'], source=item['source'])
        for row in corpus['rejected']:
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                source = self.write(directory, {'source.vive': row['source']})
                library = self.library(directory) if row['provider'] else None
                if row['id'] == 'two-roots':
                    load(source, library, source_profile='readonly-bytes')
                    continue
                if row['id'] in superseded:
                    self.assertEqual(superseded[row['id']]['historical'],
                                     dict(status='rejected', code=row['diagnostic']))
                    checked = load(source, library, source_profile='readonly-bytes')
                    if row['id']=='writable-access':
                        self.assertEqual(row['source'],superseded[row['id']]['source'])
                        self.assertEqual(checked.api(row['entry'])['profile'],'scalar-0-mutable-bytes')
                    else:self.assertEqual(checked.api(row['entry'])['profile'], 'scalar-0-readonly-bytes')
                    self.assertTrue(export(checked, row['entry'])[0])
                    continue
                with self.assertRaises(Diagnostic) as error:
                    load(source, library, source_profile='readonly-bytes')
                self.assertEqual(error.exception.code, 'S_LIBRARY' if row['id']=='mixed-resource' else row['diagnostic'])

    def test_unused_provider_does_not_change_declared_value_identities(self):
        corpus = json.loads((HERE / 'candidate.json').read_text())
        for row in corpus['accepted']:
            if row['profile'] != 'scalar-0':
                continue
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                source = self.write(directory, row['files'])
                control = load(source, source_profile='control')
                for library in (None, self.library(directory)):
                    candidate = load(source, library, source_profile='readonly-bytes')
                    self.assertEqual(control.api(row['entry']), candidate.api(row['entry']))
                    self.assertEqual(export(control, row['entry']),
                                     export(candidate, row['entry']))

    def test_resource_named_Bytes_keeps_opaque_owner_contract_and_exact_lowering(self):
        row = json.loads((HERE / 'resource-identity.json').read_text())
        library = Provider(HERE / row['provider'], resource_interface(),
                              experimental_word_outcomes=True, source_byte_bindings=True)
        control = load(HERE / row['source'], library, source_profile='control')
        candidate = load(HERE / row['source'], library, source_profile='readonly-bytes')
        self.assertEqual(control.api(), candidate.api())
        self.assertEqual(candidate.api()['fingerprint'], row['expected_fingerprint'])
        self.assertEqual(export(control, row['entry']), export(candidate, row['entry']))
        self.assertEqual(export(control, row['entry'], calls='shared'), export(candidate, row['entry'], calls='shared'))

    def test_raw_controls_remain_closed_after_normal_profile_selection(self):
        source = 'module candidate;pub run(view input:Bytes)->Bool{return true;}'
        with tempfile.TemporaryDirectory() as temporary:
            directory = Path(temporary)
            path = self.write(directory, {'source.vive': source})
            for attempt in (lambda: check(source), lambda: check(source, self.library(directory)),
                          lambda: load(path, source_profile='control')):
                with self.assertRaises(Diagnostic):
                    attempt()
        with self.assertRaises(Diagnostic):
            check('module x;pub run()->Bool{return input[0..1];}', source_profile='control')
        with self.assertRaises((Diagnostic, RuntimeError)):
            check(source, source_profile='unknown-profile')
        with self.assertRaises((Diagnostic, RuntimeError)):
            check(source, Provider(HERE / 'resource-identity-provider.vive', interface(), source_byte_bindings=True))

    def test_normal_loader_and_explicit_profile_have_identical_closed_contracts(self):
        corpus = json.loads((HERE / 'candidate.json').read_text())
        correction = json.loads((HERE / 'candidate-corrections.json').read_text())
        for row in corpus['accepted']:
            with self.subTest(case=row['id']), tempfile.TemporaryDirectory() as temporary:
                directory = Path(temporary)
                files = correction['files'] if row['id'] == correction['case'] else row['files']
                source = self.write(directory, files)
                provider = (Provider.for_source(HERE.parent / 'window-outcomes/provider.vive', interface(), directory)
                            if row['provider'] else None)
                normal = load(source, provider)
                candidate = load(source, provider, source_profile='readonly-bytes')
                self.assertEqual(normal.api(row['entry']), candidate.api(row['entry']))
                self.assertEqual(export(normal, row['entry']),
                                 export(candidate, row['entry']))

    def test_selected_scalar_api_does_not_inherit_an_unrelated_view_profile(self):
        source = 'module mixed;pub domain N=0..9;pub bytes(view input:Bytes)->Bool{return true;}pub identity(n:N)->N{return n;}'
        checked = check(source, source_profile='readonly-bytes')
        self.assertEqual(checked.api('identity')['profile'], 'scalar-0')
        self.assertEqual(checked.api('bytes')['profile'], 'scalar-0-readonly-bytes')


if __name__ == '__main__':
    unittest.main()
