"""Frozen forwarding contracts and tool boundaries; native replay is separate."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tools import context, edit
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / 'modules/forwarders'
CORPUS = json.loads((HERE/'cases.json').read_text())


def fixture(root):
    for path in HERE.glob('*.vive'):
        shutil.copy(path, root/path.name)
    return root/'bindings.vive'


class Forwarders(unittest.TestCase):
    def test_paired_grammar_admits_only_literal_binding_forms(self):
        from scripts.spec_grammar import Grammar
        grammar = Grammar((HERE.parents[2]/'spec/grammar.ebnf').read_text())
        for name in ('bindings.vive', 'asymmetric.vive', 'bridge.vive'):
            with self.subTest(source=name):
                self.assertTrue(grammar.accepts((HERE/name).read_text()))
        self.assertTrue(grammar.accepts('module m; import c; pub f=c.g(n:(1));'))
        for binding in ('1+1', 'value'):
            with self.assertRaises(ValueError):
                grammar.accepts(f'module m; import c; pub f=c.g(n:{binding});')

    def test_refusal_cli_contract_is_status_two_and_json_on_stderr(self):
        case = json.loads((HERE/'rejections.json').read_text())['cases'][0]
        with tempfile.TemporaryDirectory() as directory:
            entry = fixture(Path(directory))
            entry.write_text(entry.read_text()+'\n'+case['append'])
            result = subprocess.run([str(HERE.parents[2]/'vive'), 'check', str(entry)],
                                    text=True, capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, '')
            self.assertEqual(json.loads(result.stderr)['diagnostic']['code'], case['diagnostic'])

    def test_reference_transport_distinguishes_zero_arguments_from_bad_decimal(self):
        from surface.tests.modules.forwarders.replay import reference_inputs
        self.assertEqual(reference_inputs([{'inputs':[]}, {'inputs':[0]}, {'inputs':[1,0]}]),
                         ['-', '0', '1,0'])

    def test_asymmetric_holdouts_have_the_independent_closed_contract(self):
        corpus = json.loads((HERE/'asymmetric.json').read_text())
        actual = load(HERE/'asymmetric.vive').api()
        self.assertEqual(actual['functions'], corpus['api_contracts'])
        self.assertEqual(actual, load(HERE/'asymmetric_explicit.vive').api())

    def test_derived_api_matches_frozen_contracts_and_explicit_wrappers(self):
        checked = load(HERE/'bindings.vive')
        self.assertEqual(checked.api()['functions'], CORPUS['api_contracts'])
        self.assertEqual(checked.api(), load(HERE/'explicit.vive').api())
        for entry in CORPUS['api_contracts']:
            for emit in (lambda: export(checked, entry),
                         lambda: export(checked, entry, calls="shared")):
                source, mapping = emit()
                self.assertTrue(source)
                self.assertIn('bindings.vive', {row['source'] for row in mapping})
                self.assertIn('contracts.vive', {row['source'] for row in mapping})

    def test_frozen_rejections_are_located_in_the_authored_declaration(self):
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                root = Path(directory); entry = fixture(root)
                target = root/case['target']
                target.write_text(target.read_text()+'\n'+case['append'])
                with self.assertRaises(Diagnostic) as caught:
                    load(entry)
                self.assertEqual(caught.exception.code, case['diagnostic'])
                self.assertEqual(caught.exception.token.source, case['target'])

    def test_bound_literal_does_not_replace_an_implicitly_forwarded_input(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            formals = ','.join(['a:N', *(f'p{i}:N' for i in range(1, 10))])
            (root / 't.vive').write_text(
                f'module t; pub domain N=0..7; pub g({formals})->N{{return p8;}}')
            source = root / 'e.vive'
            source.write_text('module e; import t;\npub f=t.g(a:1);\n')
            observed = request('run', path=str(source), entry='f',
                               inputs=[0, 0, 0, 0, 0, 0, 0, 7, 0])['observation']
            self.assertEqual(observed, {'status': 'ok', 'value': 7})

    def test_declaration_context_keeps_actual_source_and_transitive_bodies(self):
        result = context.inspect(HERE/'bindings.vive', 'chained', dependencies=True)
        functions = result['functions']
        self.assertEqual(set(functions), {'chained', 'bridge.plus', 'contracts.add'})
        self.assertEqual(functions['chained']['declaration'], 'pub chained = b.plus();')
        self.assertEqual(functions['bridge.plus']['declaration'], 'pub plus = c.add(delta:1);')
        self.assertEqual(functions['bridge.plus']['bound_literals'], [['delta', 1]])
        self.assertEqual(functions['contracts.add']['body'], '{return n+delta;}')
        self.assertEqual(functions['bridge.plus']['source'], 'bridge.vive')
        self.assertEqual(functions['contracts.add']['source'], 'contracts.vive')
        self.assertEqual(functions['chained']['parameters'], [['n', 'contracts.Value']])

    def test_body_editor_refuses_declarations_without_mutating_any_source(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); entry = fixture(root)
            original = {p.name:p.read_bytes() for p in root.glob('*.vive')}
            revision = context.inspect(entry, 'plus')['revision']
            for operation in (lambda: edit.inspect(entry, 'plus'),
                    lambda: edit.apply(entry, 'plus', revision, '{return 0;}')):
                with self.assertRaises(edit.EditError) as caught:
                    operation()
                self.assertEqual(caught.exception.code, 'E_ENTRY')
            self.assertEqual(original, {p.name:p.read_bytes() for p in root.glob('*.vive')})

    def test_dependency_body_edit_preserves_api_but_invalidates_revision(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); entry = fixture(root)
            before = context.inspect(entry, 'chained', dependencies=True)
            api = load(entry).api()
            target = root/'contracts.vive'
            target.write_text(target.read_text().replace('return n+delta;', 'return delta+n;'))
            after = context.inspect(entry, 'chained', dependencies=True)
            self.assertNotEqual(before['revision'], after['revision'])
            self.assertEqual(load(entry).api(), api)
            self.assertEqual(after['functions']['contracts.add']['body'], '{return delta+n;}')

    def test_target_formal_changes_propagate_or_reject_bound_name(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); entry = fixture(root)
            target = root/'contracts.vive'; original = target.read_text()
            target.write_text(original.replace('pub add(n:Value,delta:Value)->Value{return n+delta;}',
                'pub add(value:Value,delta:Value)->Value{return value+delta;}'))
            self.assertEqual(load(entry).api('chained')['functions']['chained']['parameters'],
                             [['value', 'contracts.Value']])
            target.write_text(original.replace('delta', 'increment'))
            with self.assertRaises(Diagnostic) as caught:
                load(entry)
            self.assertEqual(caught.exception.code, 'S_FORWARD')

    def test_import_alias_and_location_do_not_change_nominal_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            entry = fixture(Path(directory))
            entry.write_text(entry.read_text().replace('as c;', 'as fresh;').replace('c.', 'fresh.'))
            self.assertEqual(load(entry).api(), load(HERE/'bindings.vive').api())

    def test_unused_forwarders_still_spend_the_frozen_elaboration_budget(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            params = ','.join(f'p{i}:N' for i in range(1024))
            (root/'target.vive').write_text('module target; pub domain N=0..7; '+
                f'pub wide({params})->N{{return p0;}}')
            entry = root/'entry.vive'
            entry.write_text('module entry; import target; pub run(n:target.N)->target.N{return n;}\n'+
                '\n'.join(f'unused{i} = target.wide();' for i in range(5)))
            with self.assertRaises(Diagnostic) as caught:
                load(entry)
            self.assertEqual(caught.exception.code, 'S_LIMIT')
            self.assertIn('forwarding elaboration', caught.exception.message)
            self.assertEqual(caught.exception.token.source, 'entry.vive')

    def test_target_errors_keep_dependency_origin(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); entry = fixture(root)
            target = root/'contracts.vive'
            target.write_text(target.read_text().replace('return n+delta;', 'return absent;'))
            with self.assertRaises(Diagnostic) as caught:
                load(entry)
            self.assertEqual(caught.exception.code, 'S_NAME')
            self.assertEqual(caught.exception.token.source, 'contracts.vive')


if __name__ == '__main__':
    unittest.main()
