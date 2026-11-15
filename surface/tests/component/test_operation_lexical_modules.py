"""Opt-in lexical modules preserve scope, snapshots, context and legacy grammar."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.operation_lexical_source import elaborate, probe
from surface.compiler.operation_units import emit_unit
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
        return path, CoreLibrary(provider, deepcopy(self.interface), output_directory=directory)

    def test_both_sources_emit_exact_qualified_code_maps_and_private_contracts(self):
        for name in self.corpus['positive']:
            with self.subTest(source=name), tempfile.TemporaryDirectory() as directory:
                text = (HERE / 'source' / name).read_text(); path, library = self.prepare(directory, text)
                checked = load(path, library, experimental_lexical=True)
                control = probe(text, library, source_name='candidate.vive')
                self.assertEqual(emit_unit(checked, 'finish'), control.emit())
                self.assertEqual(checked.operation_contract('finish'), dict(control.contract(),
                    admission=self.corpus['profile'], cleanup='no synthesized trap, cancellation, wait or finalizer'))
                self.assertEqual(checked.api()['functions'], {})

    def test_default_loader_and_context_admit_only_the_private_unit(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            checked = load(path, library)
            self.assertEqual(checked.operation_profile, 'private-lexical-operation-continuation')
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
                with patch('surface.compiler.operation_lexical_source.elaborate', side_effect=AssertionError('provider consulted')):
                    with self.assertRaises(Diagnostic) as caught: load(path, library, experimental_lexical=True)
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
            for action in (lambda: checked.api('finish'), lambda: Emitter(checked).program_export('finish'),
                           lambda: Emitter(checked).program('finish', [])):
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

    def test_changed_source_during_elaboration_is_never_returned_as_checked(self):
        for context in (False, True):
            with self.subTest(context=context), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory)
                def changed(*args):
                    value = elaborate(*args); path.write_text(path.read_text() + '\n'); return value
                with patch('surface.compiler.operation_lexical_source.elaborate', side_effect=changed):
                    with self.assertRaises(Diagnostic) as caught:
                        if context: inspect(path, 'finish', library=library, experimental_lexical=True)
                        else: load(path, library, experimental_lexical=True)
                self.assertEqual(caught.exception.code, self.corpus['stale_source'])

    def test_legacy_scalar_and_initial_outcome_grammars_do_not_change(self):
        good = ['module scalar; pub f(x:Bool)->Bool { return x; }',
                'module legacy; finish=core.target_first(value:0) { return(data,late); } else { return(both); }']
        bad = [good[0].replace('return x;', 'return absent;'), good[1].replace('return(data,late);', 'return ok(data,late);')]
        with tempfile.TemporaryDirectory() as directory:
            for text in good:
                path, library = self.prepare(directory, text)
                old, new = (load(path, library, experimental_lexical=flag) for flag in (False, True))
                self.assertEqual(old.api(), new.api())
                if hasattr(old, 'operation_contract'):
                    self.assertEqual(old.operation_contract('finish'), new.operation_contract('finish'))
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
            self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
