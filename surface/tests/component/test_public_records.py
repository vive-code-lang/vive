"""Independent public Source-only copyable-record contracts; execution unrun.

Original Sources and reused values precede implementation.
"""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/records/public'
INFORMED = PACKET / 'informed'


def fixture(row, cases):
    base = cases['accepted'][0] if 'file' in row else row
    files = {name: (PACKET / source).read_text() for name, source in base['files'].items()}
    if 'file' in row:
        files.update({name: (PACKET / source).read_text() for name, source in row.get('extra_files', {}).items()})
        for old, new in row.get('replace_once', []):
            if files[row['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[row['file']] = files[row['file']].replace(old, new)
        files[row['file']] += row.get('append', '')
    return files


def scalar_api():
    value = {'profile': 'scalar-0', 'module': 'application',
             'domains': {'shapes.Wide': [0, 63]},
             'functions': {'run': {'parameters': [['n', 'shapes.Wide'], ['flag', 'Bool']],
                                   'result': 'shapes.Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class PublicRecords(unittest.TestCase):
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

    def test_literal_recipes_and_five_reused_scalar_oracles_are_preserved(self):
        self.assertEqual(len(self.cases['accepted']), 1)
        self.assertEqual(len(self.cases['refused']), 6)
        self.assertEqual(len(self.cases['behaviors']), 5)
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('shapes.vive', fixture(row, self.cases))
        old = json.loads((ROOT / 'surface/tests/records/CASES.json').read_text())['behaviors']
        for row in self.cases['behaviors']:
            identity = row['reused_from'].split('#')[1]
            previous = next(item for item in old if item['id'] == identity)
            for key in ('inputs', 'expected', 'first_failure', 'ordering_observation'):
                self.assertEqual(row.get(key), previous.get(key))
        self.assertEqual([row['expected']['value'] for row in self.cases['behaviors']], [0, 8, 7, 18, None])

    def test_public_record_apis_preserve_logical_fields_and_close_native_layouts(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files) as checked:
            self.assertEqual(checked.api('run'), scalar_api())
            self.assertNotIn('records', checked.api('run'))
            self.assertEqual(set(checked.resources), set())
        with self.checked(files, entry='shapes.vive') as checked:
            for name, expected in self.cases['selected_source_api'].items():
                with self.subTest(helper=name):
                    api = checked.api(name)
                    self.assertEqual({key: api['functions'][name][key] for key in ('parameters', 'result')},
                                     {key: expected[key] for key in ('parameters', 'result')})
                    self.assertNotIn('surface_only', api['functions'][name])
                    self.assertIn('native_words', api['functions'][name])
                    self.assertEqual(api['records'], expected['records'])
                    self.assertEqual(api['domains'], expected['domains'])
                    self.assertNotIn('resources', api)
            default = checked.api()
            self.assertEqual(set(default['records']), {'shapes.Pair', 'shapes.Bundle'})
            self.assertEqual(set(default['functions']), {'make', 'copy', 'wrap', 'unwrap'})
            self.assertNotIn('shapes.Hidden', default['records'])
            # Do not impose unrelated changes on legacy default domain tables.

    def test_historical_plain_record_refusals_have_explicit_native_adoption(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        adoption = json.loads((PACKET.parent / 'native/ADOPTION.json').read_text())['adoptions'][0]
        self.assertEqual(self.cases['native_record_entry_refusals'], adoption['original_row'])
        self.assertEqual(files['shapes.vive'], adoption['original_source'])
        with self.checked(files, entry='shapes.vive') as checked:
            for name in self.cases['native_record_entry_refusals']['functions']:
                with self.subTest(helper=name):
                    self.assertNotIn('surface_only', checked.api(name)['functions'][name])
                    for emit in (lambda: Emitter(checked).program_export(name), lambda: emit_shared(checked, name)):
                        core, _ = emit()
                        self.assertTrue(core)

    def test_imported_constructors_snapshots_and_scalar_wrapper_emit_with_module_maps(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files) as checked:
            for strategy in ('inline', 'shared'):
                with self.subTest(strategy=strategy):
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

    def test_private_exposure_access_and_foreign_nominal_identity_stay_refused(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            self.assertGreaterEqual(caught.exception.token.line, 1)
            self.assertGreaterEqual(caught.exception.token.column, 1)
        # Explicit diagnostic adoption: the old private-Pair public signature
        # remains invalid; preserve its original profile-exclusion forecast.
        prior = ROOT / 'surface/tests/records'
        old = json.loads((prior / 'CASES.json').read_text())
        identity = 'N06-public-record-input'
        self.assertEqual(old['diagnostic_code_adoption']['codes'][identity], 'S_UNSUPPORTED')
        recipe = next(row for row in old['refused'] if row['id'] == identity)
        text = (prior / recipe['source']).read_text() + recipe['append']
        with self.assertRaises(Diagnostic) as caught:
            with self.checked({'source.vive': text}):
                pass
        self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_context_retains_ordered_public_record_dependencies_without_private_leaks(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        expected = self.cases['selected_source_api']['wrap']
        with self.checked(files, entry='shapes.vive') as checked:
            view = context.describe(checked, 'wrap')
            self.assertEqual(view['records'], expected['records'])
            self.assertEqual(view['domains'], expected['domains'])
            self.assertEqual(view['functions']['wrap']['parameters'], [['value', 'shapes.Pair']])
            self.assertEqual(view['functions']['wrap']['result'], 'shapes.Bundle')
            self.assertIsInstance(json.dumps(view), str)
        with self.checked(files) as checked:
            view = context.describe(checked, 'run', dependencies=True)
            self.assertEqual(view['records'], expected['records'])
            self.assertEqual(view['domains'], {'shapes.Wide': [0, 63], 'shapes.Count': [0, 17]})
            self.assertEqual(set(view['functions']), {'run', 'shapes.copy', 'shapes.wrap', 'shapes.unwrap'})
            self.assertNotIn('shapes.Hidden', view['records'])
            self.assertNotIn('shapes.hidden', view['functions'])
            self.assertIsInstance(json.dumps(view), str)


    def test_informed_direct_public_helper_result_projections_remain_scalar(self):
        direct = (INFORMED / 'direct-projections.vive').read_text()
        fragment = 'first := sh.copy(value).left;'
        self.assertEqual(direct.count(fragment), 1)
        grouped = direct.replace(fragment, 'first := (value).left;')
        for name, text in (('direct', direct), ('grouped', grouped)):
            files = fixture(self.cases['accepted'][0], self.cases)
            files['source.vive'] = text
            self.assertNotIn('record ', text)
            with self.subTest(form=name), self.checked(files) as checked:
                self.assertEqual(checked.api('run'), scalar_api())
                for emit in (lambda: Emitter(checked).program_export('run'), lambda: emit_shared(checked, 'run')):
                    core, mapping = emit()
                    self.assertTrue(core)
                    self.assertTrue(mapping)
                    self.assertEqual({row['source'] for row in mapping if row.get('source')},
                                     {'source.vive', 'shapes.vive'})



if __name__ == '__main__':
    unittest.main()
