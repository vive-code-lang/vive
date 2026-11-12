"""Independent bounded nested private-record checks; execution unrun by author.

No provider/Core/native calls. Independent values precede implementation; informed limits remain separate.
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
PACKET = ROOT / 'surface/tests/records/nested'
ADDITIVE = PACKET / 'informed'


def fixture(row, cases):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (PACKET / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        name = recipe['file']
        for old, new in recipe.get('replace_once', []):
            if files[name].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[name] = files[name].replace(old, new)
        files[name] += recipe.get('append', '')
    return files


def expected_run_api(*, selected=False, imported=False):
    prefix = 'nestedlib.' if imported else ''
    value = {'profile': 'scalar-0', 'module': 'application' if imported else 'nestedlib',
             'domains': {prefix + 'Wide': [0, 63]},
             'functions': {'run': {'parameters': [['n', prefix + 'Wide'], ['flag', 'Bool']],
                                   'result': prefix + 'Wide'}}}
    if not selected and not imported:
        value['domains'].update({'Count': [0, 17], 'Unrelated': [0, 99]})
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


def expected_records(prefix=''):
    return {prefix + 'Bundle': [['item', prefix + 'Leaf'], ['bonus', prefix + 'Count']],
            prefix + 'Leaf': [['value', prefix + 'Count'], ['ready', 'Bool']]}


class NestedRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())
        cls.additive = json.loads((ADDITIVE / 'CASES.json').read_text())

    def setUp(self):
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only test launched a process'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            yield load(root / 'source.vive')

    def case(self, identity):
        return next(row for row in self.cases['accepted'] if row['id'] == identity)

    def test_literal_recipes_and_original_manual_values_stay_separate_from_additions(self):
        self.assertEqual(len(self.cases['accepted']), 3)
        self.assertEqual(len(self.cases['refused']), 6)
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [1, 16, 15, 36, None, 16, 16])
        self.assertTrue(all('reused_from' not in r for r in self.cases['behaviors'][:5]))
        self.assertTrue(all('reused_from' in r for r in self.cases['behaviors'][5:]))
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('source.vive', fixture(row, self.cases))
        trap = self.cases['behaviors'][4]
        self.assertEqual(trap['expected']['status'], 'trap')
        self.assertEqual(trap['expected']['physical_output'], 987654321)
        self.assertEqual(self.additive['deeper']['reused_from'], 'B02-ready-snapshots')

    def test_snapshots_forward_records_and_scalar_wrapper_preserve_public_api(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                imported = len(row['files']) == 2
                self.assertEqual(checked.api(), expected_run_api(imported=imported))
                self.assertEqual(checked.api('run'), expected_run_api(selected=True, imported=imported))
                self.assertNotIn('records', checked.api())
                self.assertEqual(set(checked.resources), set())

    def test_both_emitters_preserve_standalone_and_module_source_maps(self):
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.checked(files) as checked:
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
                            if len(files) == 1:
                                self.assertIsNone(position.get('source'))
                            elif position.get('source'):
                                self.assertIn(position['source'], files)
                                sources.add(position['source'])
                        self.assertEqual(sources, set() if len(files) == 1 else set(files))

    def test_nested_nominal_cycles_mutation_unknown_field_and_outcome_fields_refuse(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            self.assertGreaterEqual(caught.exception.token.line, 1)
            self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_snapshot_context_closes_nested_records_but_excludes_unrelated_types(self):
        files = fixture(self.case('P01-nested-snapshots'), self.cases)
        with self.checked(files) as checked:
            view = context.describe(checked, 'snapshot')
            self.assertEqual(view['records'], expected_records())
            self.assertEqual(view['domains'], {'Count': [0, 17]})
            self.assertEqual(set(view['functions']), {'snapshot'})
            self.assertEqual(view['functions']['snapshot']['parameters'], [['value', 'Bundle']])
            self.assertEqual(view['functions']['snapshot']['result'], 'Bundle')
            self.assertNotIn('Unused', view['records'])
            self.assertNotIn('Unrelated', view['domains'])
            self.assertIsInstance(json.dumps(view), str)

    def test_expanded_context_preserves_nested_private_helper_composition(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                imported = len(row['files']) == 2
                prefix = 'nestedlib.' if imported else ''
                view = context.describe(checked, 'run', dependencies=True)
                self.assertEqual(view['records'], expected_records(prefix))
                self.assertEqual(view['domains'], {prefix + 'Wide': [0, 63], prefix + 'Count': [0, 17]})
                functions = {'run', prefix + 'snapshot', prefix + 'extract'}
                if imported:
                    functions.add('nestedlib.run')
                self.assertEqual(set(view['functions']), functions)
                self.assertEqual(view['functions'][prefix + 'extract']['result'], prefix + 'Leaf')
                self.assertIsInstance(json.dumps(view), str)

    def test_informed_four_level_chain_has_no_permanent_two_level_ceiling(self):
        text = (ADDITIVE / self.additive['deeper']['source']).read_text()
        with self.checked({'source.vive': text}) as checked:
            self.assertEqual(checked.api('run'), expected_run_api(selected=True))
            view = context.describe(checked, 'deep_snapshot')
            records = expected_records()
            records.update({'Shell': [['data', 'Bundle']], 'Crate': [['shell', 'Shell']]})
            self.assertEqual(view['records'], records)
            self.assertEqual(view['domains'], {'Count': [0, 17]})
            for emit in (lambda: Emitter(checked).program_export('run'), lambda: emit_shared(checked, 'run')):
                core, mapping = emit()
                self.assertTrue(core)
                self.assertTrue(mapping)

    def test_informed_exponential_layout_refuses_with_existing_slot_budget(self):
        control = self.additive['limit']
        self.assertEqual(control['leaf_width'], 512)
        self.assertEqual(control['existing_generated_slot_budget'], 256)
        text = (ADDITIVE / control['source']).read_text()
        for strategy in ('inline', 'shared'):
            with self.subTest(strategy=strategy), self.assertRaises(Diagnostic) as caught:
                # Early bounded width refusal or emission-budget refusal is valid;
                # neither stage may proceed to an oversized emitted product.
                with self.checked({'source.vive': text}) as checked:
                    if strategy == 'inline':
                        Emitter(checked).program_export('run')
                    else:
                        emit_shared(checked, 'run')
            self.assertEqual(caught.exception.code, control['expected_code'])


if __name__ == '__main__':
    unittest.main()
