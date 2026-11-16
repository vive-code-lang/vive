"""Frozen public module, custody and context boundaries for operation bodies."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Provider
from surface.tests.native import Diagnostic, bind_inputs, export
from surface.tests.native import load
from surface.tools.authored_source import Graph
from surface.tests.fixtures.operations import emit_unit, operation_contract
from surface.tools.context import inspect
from surface.tools.edit import EditError, body_span
from scripts.spec_grammar import Grammar

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT/'surface/tests/operations/composition'
PROVIDER = ROOT/'core/bench/resource/owned-read/protocol.vive'


class OperationBodyUnits(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((HERE/'continuation-source.json').read_text())
        cls.public = json.loads((HERE/'public-source.json').read_text())
        cls.base = (HERE/cls.corpus['base']).read_text()
        record = json.loads((ROOT/'docs/spec/results/surface-operation-continuation-probe.json').read_text())
        cls.controls = {row['id']: row for row in record['body_sources']['positive']}
        cls.interface = json.loads(next(c['stdout'] for c in record['commands'] if c['label']=='baseline-body-query'))

    def prepare(self, directory, source=None, interface=None):
        path = Path(directory)/'client.vive'; path.write_text(self.base if source is None else source)
        return path, Provider(PROVIDER, self.interface if interface is None else interface, directory)

    def test_five_frozen_sources_preserve_probe_contracts_and_maps(self):
        for case in self.corpus['positive']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, case['source'])
                checked = load(path, library)
                code, mapping = emit_unit(checked, 'finish')
                control = self.controls[case['id']]
                # These older probes inserted an extra blank before the procedure.
                first = next(i for i,line in enumerate(code.splitlines(),1) if line.startswith('private proc '))
                frozen = control['source_map']
                self.assertEqual([(r['core_line']-first,r['line'],r['column']) for r in mapping],
                                 [(r['core_line']-frozen[0]['core_line'],r['line'],r['column']) for r in frozen])
                self.assertEqual({r['source'] for r in mapping}, {'client.vive'})
                contract = operation_contract(checked, 'finish')
                for key,value in control['contract'].items():
                    if key != 'experimental':
                        self.assertEqual(contract[key], value, key)
                self.assertEqual(contract['admission'], 'private-operation-continuation')
                self.assertEqual(checked.api()['functions'], {})

    def test_spec_grammar_keeps_operation_words_contextual(self):
        grammar = Grammar((ROOT/'surface/spec/grammar.ebnf').read_text())
        for case in self.corpus['positive']:
            self.assertTrue(grammar.accepts(case['source']))
        # Existing identifiers and explicit import precedence remain available.
        self.assertTrue(grammar.accepts('module names; import provider as core; '+
                                       'pub drop()->Bool { return true; } '+
                                       'pub exchange()->Bool { return drop(); }'))
        for name in ('drop', 'exchange'):
            source = self.base.replace('observed', name)
            with self.subTest(name=name), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, source)
                self.assertTrue(grammar.accepts(source))
                checked = load(path, library)
                self.assertEqual(operation_contract(checked, 'finish')['ordinary_exits']['ok'], ['slot', name, 'late'])

    def test_original_twenty_six_refusals_keep_codes_and_source_locations(self):
        for case in self.corpus['negative']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, self.base.replace(case['old'], case['new']))
                with self.assertRaises(Diagnostic) as caught: load(path, library)
                self.assertEqual((caught.exception.code, caught.exception.token.line, caught.exception.token.source),
                                 (case['code'], case['line'], 'client.vive'))

    def test_eighteen_frozen_module_refusals(self):
        for case in self.public['negative']:
            source = case.get('source', self.base)
            if 'old' in case: source = source.replace(case['old'], case['new'])
            if 'insert_after_module' in case:
                source = source.replace('module completion;\n', 'module completion;\n'+case['insert_after_module'])
            source += case.get('append', '')
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, source)
                for name, text in case.get('files', {}).items(): (Path(directory)/name).write_text(text)
                with self.assertRaises(Diagnostic) as caught:
                    load(path, library if case.get('core_library', True) else None)
                self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_private_body_grants_no_public_host_or_import_authority(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            checked = load(path, library)
            for call in (lambda: checked.api('finish'), lambda: export(checked, 'finish'),
                         lambda: bind_inputs(checked, 'finish', [])):
                with self.assertRaises(Diagnostic) as caught: call()
                self.assertEqual(caught.exception.code, 'S_ENTRY')
            with self.assertRaises(Diagnostic) as caught: emit_unit(checked, 'unknown')
            self.assertEqual(caught.exception.code, 'S_OPERATION')
            with self.assertRaises(EditError) as caught: body_span(path.read_text(), 'finish')
            self.assertEqual(caught.exception.code, 'E_ENTRY')
            path.rename(Path(directory)/'completion.vive')
            entry = Path(directory)/'root.vive'
            entry.write_text('module root; import completion as c; pub main()->Bool { return true; }')
            with self.assertRaises(Diagnostic) as caught: load(entry, library)
            self.assertEqual(caught.exception.code, 'S_OPERATION')

    def test_all_context_formats_keep_both_bodies_and_complete_contracts(self):
        source = next(c['source'] for c in self.corpus['positive'] if c['id']=='explicit-refusal')
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, source)
            for mode in ('structured', 'source', 'auto'):
                with self.subTest(mode=mode):
                    result = inspect(path, 'finish', library=library, output_format=mode)
                    contract = result.get('functions', result.get('operation_contracts'))['finish']
                    self.assertEqual(contract['body'], 'private operation continuations')
                    self.assertIn('else {\n  return (both);\n}', contract['declaration'])
                    self.assertEqual(contract['ordinary_exits'], {'ok':['slot','observed','late'], 'err':['slot','both']})
                    self.assertEqual(contract['identity_forwarded_exits'], [])
                    self.assertEqual([r['name'] for r in contract['roles']], ['slot','both','notice','observed','late'])
                    self.assertEqual(contract['bound_literals'], {'value':0})
                    self.assertEqual(result['boundaries']['core_admission'], 'not-run')
                    self.assertIn('libraries unbound', result['boundaries']['revision'])

    def test_unchanged_source_revision_does_not_certify_the_provider(self):
        changed = deepcopy(self.interface)
        target = next(p for p in changed['procedures'] if p['name']=='target_first')
        target['formals'].append(dict(name='extra', ty={'kind':'nominal','name':'LateAck','arguments':[]},
                                     loanFrom='slot', entry=False, ok=False, err=True))
        with tempfile.TemporaryDirectory() as directory:
            path, first = self.prepare(directory)
            second = Provider(PROVIDER, changed, directory)
            a, b = (inspect(path, 'finish', library=library) for library in (first, second))
            self.assertEqual(a['revision'], b['revision'])
            self.assertNotEqual(a['functions'], b['functions'])
            self.assertEqual(b['functions']['finish']['ordinary_exits']['err'], ['slot','both','extra'])

    def test_stale_source_and_hidden_frame_overflow_reject_in_module_loader(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory)
            graph = Graph(path, path.read_bytes())
            path.write_text(self.base.replace('777','778'))
            self.assertFalse(graph.unchanged())
            self.assertEqual(graph.source_files(), {'client.vive': self.base})
            words = ['n'+str(i) for i in range(251)]
            path.write_text('module completion; finish = core.target_first(value:0) { '+
                           ' '.join(n+' := 0;' for n in words)+' drop(data); return ('+
                           ','.join(words+['late'])+'); }')
            with self.assertRaises(Diagnostic) as caught: load(path, library)
            self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__':
    unittest.main()
