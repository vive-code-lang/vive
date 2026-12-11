"""Frozen source admission, private visibility and complete context contracts."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Provider
from surface.tests.native import Diagnostic, bind_inputs, export
from surface.tests.native import load
from surface.tests.fixtures.operations import emit_unit, operation_contract
from surface.tools.context import inspect
from surface.tools.edit import EditError, body_span

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT/'surface/tests/operations/split'
PROVIDER = ROOT/'core/bench/resource/owned-read/protocol.vive'


class OperationForwarding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = json.loads((FIXTURE/'forwarding-source.json').read_text())
        report = json.loads((ROOT/'docs/spec/results/surface-operation-split-planned.json').read_text())
        cls.interface = json.loads(next(r for r in report['commands'] if r['label']=='provider-query')['stdout'])

    def prepare(self, directory, case):
        path = Path(directory)/'client.vive'; path.write_text(case['source'])
        for name, source in case.get('files', {}).items():
            (Path(directory)/name).write_text(source)
        library = Provider(PROVIDER, self.interface, directory) if case.get('core_library', True) else None
        return path, library

    def test_frozen_positive_cases_and_explicit_import_precedence(self):
        for case in self.corpus['positive']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, case)
                checked = load(path, library)
                if case['id'] == 'legacy-core-import':
                    self.assertEqual(checked.functions['finish']['result'], 'Bool')
                else:
                    entry, literals = {'split-zero': ('finish', {'value': 0}),
                                      'split-upper': ('finish', {'value': 4294967295}),
                                      'consuming-terminal': ('retire', {}),
                                      'submit-ready-and-backing': ('start', {'allow': 1})}[case['id']]
                    self.assertEqual(operation_contract(checked, entry)['bound_literals'], literals)
                    self.assertEqual(checked.api()['functions'], {})

    def test_frozen_refusals(self):
        for case in self.corpus['negative']:
            with self.subTest(case=case['id']), tempfile.TemporaryDirectory() as directory:
                path, library = self.prepare(directory, case)
                with self.assertRaises(Diagnostic) as error: load(path, library)
                self.assertEqual(error.exception.code, case['diagnostic'])
                if case['id'] == 'missing-provider':
                    self.assertEqual((error.exception.token.line, error.exception.token.column), (2, 1))

    def test_flat_unit_keeps_private_api_and_host_entry_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, self.corpus['positive'][0])
            checked = load(path, library)
            contract = operation_contract(checked, 'finish')
            self.assertEqual(contract['ordinary_exits'], {'ok':['slot','data','late'], 'err':['slot','both']})
            self.assertEqual({r['name']:r['anchor'] for r in contract['roles']},
                             {'slot':None,'both':'slot','notice':'slot','data':None,'late':'slot'})
            for call in (lambda: checked.api('finish'), lambda: export(checked, 'finish'),
                         lambda: bind_inputs(checked, 'finish', [])):
                with self.assertRaises(Diagnostic) as error: call()
                self.assertEqual(error.exception.code, 'S_ENTRY')
            emitted, mapping = emit_unit(checked, 'finish')
            self.assertTrue(emitted.startswith('import '))
            self.assertTrue(mapping)
            self.assertTrue(all(row['line']==2 and row['source']=='client.vive' for row in mapping))

    def test_every_context_format_retains_the_inferred_owning_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, self.corpus['positive'][0])
            for mode in ('structured', 'source', 'auto'):
                with self.subTest(mode=mode):
                    result = inspect(path, 'finish', library=library, output_format=mode)
                    contracts = result.get('functions', result.get('operation_contracts'))
                    self.assertEqual(contracts['finish']['ordinary_exits'],
                                     {'ok':['slot','data','late'], 'err':['slot','both']})
                    self.assertFalse(contracts['finish']['public'])
                    self.assertEqual(contracts['finish']['bound_literals'], {'value':0})
                    self.assertEqual([r['name'] for r in contracts['finish']['roles']],
                                     ['slot', 'both', 'notice', 'data', 'late'])
                    self.assertEqual(result['boundaries']['core_admission'], 'not-run')

    def test_full_source_cannot_hide_the_contract_of_an_unselected_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, self.corpus['positive'][0])
            path.write_text(path.read_text()+'start = core.submit(allow:1);\n')
            selected = inspect(path, 'finish', library=library)
            self.assertEqual(set(selected['functions']), {'finish'})
            self.assertEqual(selected['omitted_functions'], 1)
            for mode in ('source', 'auto'):
                result = inspect(path, 'finish', library=library, output_format=mode)
                if result.get('format') != 'source':
                    self.assertEqual(result['omitted_functions'], 1)
                    continue
                self.assertEqual(set(result['operation_contracts']), {'finish', 'start'})
                self.assertEqual(result['omitted_functions'], 0)
                start = result['operation_contracts']['start']
                self.assertEqual(start['ordinary_exits'], {'ok':['slot','op'], 'err':['slot','ready','data']})
                self.assertEqual(start['bound_literals'], {'allow':1})

    def test_importing_an_operation_unit_and_editing_a_nonexistent_body_reject(self):
        with tempfile.TemporaryDirectory() as directory:
            path, library = self.prepare(directory, self.corpus['positive'][0])
            path = path.rename(Path(directory)/'completion.vive')
            entry = Path(directory)/'root.vive'
            entry.write_text('module root;\nimport completion as c;\npub main()->Bool { return true; }\n')
            with self.assertRaises(Diagnostic) as error: load(entry, library)
            self.assertEqual(error.exception.code, 'S_OPERATION')
            with self.assertRaises(EditError) as error: body_span(path.read_text(), 'finish')
            self.assertEqual(error.exception.code, 'E_ENTRY')


if __name__ == '__main__':
    unittest.main()
