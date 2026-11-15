"""Independent record-valued Result error controls; author did not inspect compiler.

Manual inputs frozen at f1cbfca9c; Root integration only repoints the test paths.
"""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/records/outcomes/errors'


def fixture(row, cases, packet=PACKET):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (packet / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        files.update({name: (packet / source).read_text() for name, source in recipe.get('extra_files', {}).items()})
        for old, new in recipe.get('replace_once', []):
            if files[recipe['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[recipe['file']] = files[recipe['file']].replace(old, new)
        files[recipe['file']] += recipe.get('append', '')
    return files


def scalar_api():
    value = {'profile': 'scalar-0', 'module': 'application',
             'domains': {'failures.Wide': [0, 255]},
             'functions': {'run': {'parameters': [['n', 'failures.Wide'], ['ok', 'Bool']],
                                   'result': 'failures.Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class RecordResultErrors(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

    def setUp(self):
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only test launched a process'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files, entry='source.vive'):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            yield load(root / entry)

    def test_fourteen_manual_rows_recipes_and_private_width_directions_are_frozen(self):
        self.assertEqual(len(self.cases['accepted']), 2)
        self.assertEqual(len(self.cases['refused']), 8)
        self.assertEqual([row['expected']['value'] for row in self.cases['behaviors']],
                         [14, 28, 48, 50, 63, None, None, 24, 38, 58, 50, 63, None, None])
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('failures.vive', fixture(row, self.cases))
        widths = self.cases['widths']
        self.assertEqual((widths['Four'], widths['Fault']), (4, 3))
        self.assertEqual(widths['down'], {'source_result_words': 5, 'destination_result_words': 4})
        self.assertEqual(widths['up'], {'source_result_words': 4, 'destination_result_words': 5})
        for row in self.cases['behaviors']:
            if row['expected']['status'] == 'trap':
                self.assertEqual(row['expected']['physical_output'], 987654321)

    def test_error_only_public_api_closes_fault_fields_without_success_record_leak(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='failures.vive') as checked:
            narrow = checked.api('make_narrow')
            self.assertEqual(narrow['functions']['make_narrow'], {
                'parameters': [['n', 'failures.Wide'], ['ok', 'Bool']],
                'result': {'Result': ['failures.Count', 'failures.Fault']},
                'native_words': {'carrier': 'word-leaves-v1',
                    'parameters': [['n', 0, 1], ['ok', 1, 1]], 'result_words': 4,
                    'input_formals': ['v4', 'v5'], 'output_formals': ['v0', 'v1', 'v2', 'v3']}})
            self.assertEqual(narrow['records'], {'failures.Fault': self.cases['closed_records']['failures.Fault']})
            domains = {'failures.Wide': [0, 255], 'failures.Count': [0, 17],
                       'failures.At': [0, 3], 'failures.Code': [0, 0]}
            self.assertEqual(narrow['domains'], domains)
            inspect = checked.api('inspect')
            self.assertEqual(inspect['functions']['inspect'], {
                'parameters': [['value', {'Result': ['failures.Count', 'failures.Fault']}]],
                'result': 'failures.Wide', 'native_words': {
                    'carrier': 'word-leaves-v1', 'parameters': [['value', 0, 4]], 'result_words': 1,
                    'input_formals': ['v1','v2','v3','v4'], 'output_formals': ['v0']}})
            self.assertEqual(inspect['records'], narrow['records'])
            self.assertEqual(inspect['domains'], domains)
            wide = checked.api('make_wide')
            self.assertEqual(wide['records'], self.cases['closed_records'])
            self.assertNotIn('hidden', checked.api()['functions'])
            self.assertIsInstance(json.dumps(checked.api()), str)

    def test_known_record_error_producers_and_input_emit_native_entries(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='failures.vive') as checked:
            for name in self.cases['native_entry_refusals']['functions']:
                if name in {'make_wide', 'make_narrow'}:
                    # #425 permits scalar-input record-valued success/error producers only.
                    function = checked.api(name)['functions'][name]
                    self.assertNotIn('surface_only', function)
                    self.assertEqual(function['native_words']['result_words'], 5 if name == 'make_wide' else 4)
                    for emit in (lambda: Emitter(checked).program_export(name),
                                 lambda: emit_shared(checked, name)):
                        core, mapping = emit(); self.assertTrue(core); self.assertTrue(mapping)
                    continue
                self.assertEqual(name, 'inspect')
                function = checked.api(name)['functions'][name]
                self.assertNotIn('surface_only', function)  # Explicit #426 input-only adoption.
                self.assertEqual(function['native_words']['parameters'], [['value', 0, 4]])
                self.assertEqual(function['native_words']['result_words'], 1)
                for strategy in ('inline', 'shared'):
                    core, mapping = (Emitter(checked).program_export(name) if strategy == 'inline'
                                     else emit_shared(checked, name))
                    self.assertTrue(core); self.assertTrue(mapping)

    def test_both_question_directions_preserve_scalar_entry_and_module_maps(self):
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.checked(files) as checked:
                self.assertEqual(checked.api('run'), scalar_api())
                self.assertNotIn('records', checked.api('run'))
                self.assertNotIn('sums', checked.api('run'))
                for strategy in ('inline', 'shared'):
                    core, mapping = (Emitter(checked).program_export('run') if strategy == 'inline'
                                     else emit_shared(checked, 'run'))
                    self.assertTrue(core)
                    self.assertTrue(mapping)
                    sources = set()
                    for position in mapping:
                        self.assertIs(type(position['core_line']), int)
                        self.assertGreaterEqual(position['core_line'], 1)
                        self.assertLessEqual(position['core_line'], len(core.splitlines()))
                        self.assertGreaterEqual(position['line'], 1)
                        self.assertGreaterEqual(position['column'], 1)
                        if position.get('source'):
                            self.assertIn(position['source'], files)
                            sources.add(position['source'])
                    self.assertEqual(sources, set(files))

    def test_inferred_private_input_and_fault_context_keep_complete_exact_contracts(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                down = row['id'] == 'P01-error-transport-down'
                argument = 'Result[failures.Four,failures.Fault]' if down else 'Result[failures.Count,failures.Fault]'
                result = 'Result[failures.Wide,failures.Fault]' if down else 'Result[failures.Four,failures.Fault]'
                self.assertEqual(str(checked.functions['convert'].parameter_types[0].root().name), argument)
                view = context.describe(checked, 'convert')
                self.assertEqual(view['functions']['convert']['parameters'], [['value', argument]])
                self.assertEqual(view['functions']['convert']['result'], result)
                self.assertEqual(view['records'], self.cases['closed_records'])
                domains = {'failures.Count': [0, 17], 'failures.Code': [0, 0], 'failures.At': [0, 3]}
                if down:
                    domains['failures.Wide'] = [0, 255]
                self.assertEqual(view['domains'], domains)
                fault = context.describe(checked, 'fault_score')
                self.assertEqual(fault['records'], {'failures.Fault': self.cases['closed_records']['failures.Fault']})
                self.assertEqual(fault['domains'], {
                    'failures.Wide': [0, 255], 'failures.At': [0, 3], 'failures.Code': [0, 0]})
                self.assertIsInstance(json.dumps(view), str)
                self.assertIsInstance(json.dumps(fault), str)

    def test_nominal_scope_core_exclusions_and_raw_checked_privacy_refuse(self):
        for row in self.cases['refused']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(files):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            if row['id'] in {'N03-private-error-record-exposure', 'N04-private-fault-field-domain'}:
                with self.subTest(direct=row['id']), self.assertRaises(Diagnostic) as caught:
                    Checked(files['failures.vive'])
                self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_historical_record_error_exclusions_are_explicit_admission_adoptions(self):
        for adoption in self.cases['adoptions']:
            path = ROOT / adoption['cases']
            old = json.loads(path.read_text())
            row = next(item for item in old['refused'] if item['id'] == adoption['id'])
            self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
            with self.subTest(adoption=adoption['id']), self.checked(fixture(row, old, path.parent)) as checked:
                Emitter(checked).program_export('run')
                emit_shared(checked, 'run')
        # Original historical CASES and their exclusion predictions remain intact.

    def test_separate_legacy_scalar_error_result_entry_remains_native(self):
        control = self.cases['scalar_error_control']
        files = {'source.vive': (PACKET / control['source']).read_text()}
        with self.checked(files) as checked:
            api = checked.api('run')
            self.assertEqual(api['functions']['run']['result'], control['expected_result_descriptor'])
            self.assertFalse(api['functions']['run'].get('surface_only', False))
            self.assertNotIn('records', api)
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')
        self.assertEqual(control['native_words'], 2)
        # Actual legacy two-output native receipt is Root-owned, not established
        # by Source admission or private field-width reasoning alone.


if __name__ == '__main__':
    unittest.main()
