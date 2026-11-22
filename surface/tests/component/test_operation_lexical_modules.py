"""Opt-in lexical modules preserve scope, snapshots, context and legacy grammar."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from surface.tools.authored_source import Graph

from surface.tests.native import Provider
from surface.tests.native import Diagnostic, bind_inputs, export
from surface.tests.native import load
from surface.tests.fixtures.operations import emit_unit, operation_contract
from surface.tools.context import inspect
from surface.tools.edit import EditError, body_span

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/operations/whole_read/lexical'


class LexicalModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((HERE / 'modules/cases.json').read_text())
        cls.source = (HERE / 'source/selector.vive').read_text()
        record = json.loads((ROOT / 'docs/research/results/operation-lexical-source-selector.json').read_text())
        cls.interface = json.loads(next(c['stdout'] for c in record['commands'] if c['label'] == 'baseline-query'))

    def prepare(self, directory, source=None):
        path = Path(directory) / 'candidate.vive'; path.write_text(self.source if source is None else source)
        provider = Path(directory) / 'provider.vive'
        provider.write_text((ROOT / 'core/bench/resource/owned-read/protocol.vive').read_text() +
                            (ROOT / 'core/bench/resource/read-continuations/fixture.vive.in').read_text())
        return path, Provider(provider, deepcopy(self.interface), output_directory=directory)

    def test_both_sources_emit_exact_qualified_code_maps_and_private_contracts(self):
        expected = json.loads((HERE/'source/boundary.json').read_text())['formals']
        reference = None
        for name in self.corpus['positive']:
            with self.subTest(source=name), tempfile.TemporaryDirectory() as directory:
                text = (HERE/'source'/name).read_text()
                path, library = self.prepare(directory, text)
                checked = load(path, library, experimental_lexical=True)
                core, mappings = emit_unit(checked, 'finish')
                public = load(path, library)
                self.assertEqual((core,mappings),emit_unit(public,'finish'))
                if reference is not None: self.assertEqual(core,reference)
                reference = core
                contract = operation_contract(checked, 'finish')
                self.assertEqual(contract['roles'], expected)
                self.assertEqual(contract['admission'],self.corpus['profile'])
                self.assertEqual(checked.api()['functions'], {})

    def test_default_loader_and_context_admit_only_the_private_unit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            checked = load(path, library)
            self.assertEqual(operation_contract(checked, 'finish')['admission'], 'private-lexical-operation-continuation')
            self.assertEqual(checked.api()['functions'], {})
            contract = inspect(path, 'finish', library=library)['functions']['finish']
            self.assertFalse(contract['public']); self.assertNotIn('experimental', contract)
            self.assertEqual(contract['source_form'], 'lexical continuation')
            with self.assertRaises(EditError) as caught: body_span(path.read_text(), 'finish')
            self.assertEqual(caught.exception.code, 'E_ENTRY')

    def test_frozen_standalone_scope_refusals_precede_provider_elaboration(self):
        head, body = self.source.split(';', 1)
        for case in self.corpus['scope_refusals']:
            text = head + ';\n' + case.get('prefix', '') + body.lstrip() + case.get('suffix', '')
            if 'extra_lexical' in case: text += '\n' + body.replace('finish(', case['extra_lexical'] + '(', 1)
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, text)
                for name, contents in case.get('files', {}).items(): (Path(directory) / name).write_text(contents)
                for provider in (None, library):
                    with self.assertRaises(Diagnostic) as caught: load(path, provider, experimental_lexical=True)
                    self.assertEqual(caught.exception.code, case['code'])

    def test_direct_and_transitive_private_imports_are_recognized(self):
        for case in self.corpus['import_refusals']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, case['entry'])
                (Path(directory) / 'dependency.vive').write_text(self.source.replace('module lexical;', 'module dependency;', 1))
                if 'bridge' in case: (Path(directory) / 'bridge.vive').write_text(case['bridge'])
                with self.assertRaises(Diagnostic) as caught: load(path, library, experimental_lexical=True)
                self.assertEqual(caught.exception.code, case['code'])

    def test_missing_provider_private_api_host_exports_and_missing_unit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            with self.assertRaises(Diagnostic) as caught: load(path, experimental_lexical=True)
            self.assertEqual(caught.exception.code, self.corpus['missing_provider'])
            checked = load(path, library, experimental_lexical=True)
            for action in (lambda: checked.api('finish'), lambda: export(checked, 'finish'),
                           lambda: bind_inputs(checked, 'finish', [])):
                with self.assertRaises(Diagnostic) as caught: action()
                self.assertEqual(caught.exception.code, self.corpus['public_entry'])
            with self.assertRaises(Diagnostic) as caught: emit_unit(checked, 'missing')
            self.assertEqual(caught.exception.code, self.corpus['missing_unit'])

    def test_context_modes_keep_extra_header_calls_entire_span_and_positions(self):
        for name in self.corpus['positive']:
            text = '// leading comment\n\n' + (HERE / 'source' / name).read_text()
            with self.subTest(source=name), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, text)
                for mode in ('structured', 'source', 'auto'):
                    result = inspect(path, 'finish', library=library, output_format=mode, experimental_lexical=True)
                    contract = result.get('functions', result.get('operation_contracts'))['finish']
                    self.assertEqual(contract['declaration'], text.split(';', 1)[1].strip())
                    self.assertEqual(contract['body'], 'private lexical operation continuations')
                    self.assertEqual(contract['extra_inputs'][0]['name'], 'ack')
                    self.assertEqual(len(contract['resolved_calls']), 7)
                    self.assertEqual(len(contract['locations']['calls']), 7)
                    self.assertEqual(contract['locations']['inputs'],
                                     [dict(name='ack', line=4, column=8, source='candidate.vive')])
                    self.assertFalse(contract['public']); self.assertTrue(contract['experimental'])
                    self.assertEqual(result['boundaries']['core_admission'], 'not-run')
                    self.assertIn('libraries unbound', result['boundaries']['revision'])
                checked = load(path, library, experimental_lexical=True)
                _, maps = emit_unit(checked, 'finish')
                self.assertTrue(all(item['line'] >= 4 and item['source'] == 'candidate.vive' for item in maps))

    def test_checked_lexical_graph_detects_a_changed_file(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            graph = Graph(path, path.read_bytes(), experimental_lexical=True)
            first = graph.selection('finish', library, include_context=True)
            self.assertEqual(first['description']['functions']['finish']['source_target'], 'core.target_first')
            path.write_text(path.read_text()+'\n')
            self.assertFalse(graph.unchanged())
            self.assertEqual(graph.source_files(), {'candidate.vive':self.source})

    def test_legacy_scalar_and_initial_outcome_grammars_do_not_change(self):
        good = ['module scalar; pub f(x:Bool)->Bool { return x; }',
                'module legacy; finish=core.target_first(value:0) { return(data,late); } else { return(both); }']
        bad = [good[0].replace('return x;', 'return absent;'), good[1].replace('return(data,late);', 'return ok(data,late);')]
        with tempfile.TemporaryDirectory() as directory:
            for text in good:
                path, library = self.prepare(directory, text)
                old, new = (load(path, library, experimental_lexical=flag) for flag in (False, True))
                self.assertEqual(old.api(), new.api())
                if text == good[1]:
                    self.assertEqual(operation_contract(old, 'finish'), operation_contract(new, 'finish'))
                    self.assertEqual(emit_unit(old, 'finish'), emit_unit(new, 'finish'))
            for text in bad:
                path, library = self.prepare(directory, text); errors = []
                for flag in (False, True):
                    with self.assertRaises(Diagnostic) as caught: load(path, library, experimental_lexical=flag)
                    e = caught.exception; errors.append((e.code, e.message, e.token.line, e.token.column))
                self.assertEqual(errors[0], errors[1])

    def test_frozen_source_refusals_and_graph_byte_budget_remain_independent(self):
        cases = json.loads((HERE / 'source/cases.json').read_text())['negative']
        with tempfile.TemporaryDirectory() as directory:
            for case in cases:
                path, library = self.prepare(directory, self.source.replace(case['old'], case['new']))
                with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                    load(path, library, experimental_lexical=True)
                self.assertEqual(caught.exception.code, case['code'])
            path, _ = self.prepare(directory, self.source + '\n//' + 'x' * 65536)
            with self.assertRaises(Diagnostic) as caught: load(path, experimental_lexical=True)
            self.assertEqual(caught.exception.code, 'S_LIBRARY')


if __name__ == '__main__':
    unittest.main()
