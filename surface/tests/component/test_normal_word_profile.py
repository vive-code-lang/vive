"""Apply the actual module checker to the frozen declaration boundary."""
from surface.tests.retained_evidence.core_source import for_replay
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/multi-output/admission'
REPORT = ROOT / 'docs/research/results/structured-word-calls/admission/declarations.json'


class NormalWordProfile(unittest.TestCase):
    def fixture(self, case):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        directory = Path(temporary.name)
        provider, source = directory / 'provider.vive', directory / 'source.vive'
        provider.write_text(for_replay(case['provider']))
        source.write_text(case['source'])
        return source, provider

    def test_source_profile_accepts_only_the_frozen_positive_module_shapes(self):
        report = json.loads(REPORT.read_text())
        positive = {r['id']: r for r in report['cases'] if r['internal']['status'] == 'internal-declaration-emission'}
        self.assertEqual(set(positive), {'separate-outputs', 'shared-output', 'empty-alternatives'})
        for name, case in positive.items():
            source, provider = self.fixture(case)
            with self.subTest(case=name):
                checked = load(source, library=CoreLibrary.for_source(provider, case['interface']))
                self.assertEqual(checked.api('run'), case['internal']['api'])

    def test_source_profile_preserves_all_frozen_unsupported_boundary_diagnostics(self):
        report = {r['id']: r for r in json.loads(REPORT.read_text())['cases']}
        for frozen in json.loads((HERE / 'declarations.json').read_text())['cases']:
            if frozen['internal_expected'] == 'accepted':
                continue
            source, provider = self.fixture(frozen)
            with self.subTest(case=frozen['id']), self.assertRaises(Diagnostic) as caught:
                load(source, library=CoreLibrary.for_source(provider, report[frozen['id']]['interface']))
            self.assertEqual(caught.exception.code, frozen['internal_expected'])

    def test_raw_private_control_stays_closed_for_the_same_positive_sources(self):
        for case in json.loads(REPORT.read_text())['cases']:
            if case['internal']['status'] != 'internal-declaration-emission':
                continue
            source, provider = self.fixture(case)
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                load(source, library=CoreLibrary(provider, case['interface']))
            self.assertEqual(caught.exception.code, 'S_LIBRARY')

    def test_module_adapter_preserves_lexical_binding_and_existing_public_contracts(self):
        case = json.loads(REPORT.read_text())['cases'][0]
        source, provider = self.fixture(case)
        (source.parent / 'extra.vive').write_text('module extra; pub domain M=0..9; pub other(n:M)->M{return n;}')
        original = case['source'].replace('module word_declaration_candidate;',
            'module word_declaration_candidate; import extra;')
        source.write_text(original)
        with self.assertRaises(Diagnostic) as caught:
            load(source, library=CoreLibrary.for_source(provider, case['interface']))
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')
        source.write_text(original.replace('domain N=', 'pub domain N=').replace('sum Answer', 'pub sum Answer'))
        checked = load(source, library=CoreLibrary.for_source(provider, case['interface']))
        self.assertEqual([plan.procedure for plan in checked.externals.values()], ['deliver'])
        self.assertEqual(checked.api('run')['functions']['run']['result'], 'word_declaration_candidate.Answer')
        with self.assertRaises(Diagnostic) as caught:
            load(source, library=CoreLibrary(provider, case['interface']))
        self.assertEqual(caught.exception.code, 'S_LIBRARY')


if __name__ == '__main__':
    unittest.main()
