"""Independent irrefutable copyable record-binding checks; author execution unrun.

ROOT parents[3], PACKET sibling private folder; repoint at integration.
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
PACKET = ROOT / 'surface/tests/records/bindings'


def fixture(row, cases):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (PACKET / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        for old, new in recipe.get('replace_once', []):
            if files[recipe['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[recipe['file']] = files[recipe['file']].replace(old, new)
        files[recipe['file']] += recipe.get('append', '')
    return files


def expected_api(identity):
    imported = identity == 'P03-imported-public-call-rhs'
    prefix = 'shapes.' if imported else ''
    module = 'application' if imported else 'nestedlib' if identity == 'P02-child-record-bindings' else 'records'
    value = {'profile': 'scalar-0', 'module': module,
             'domains': {prefix + 'Wide': [0, 63]},
             'functions': {'run': {'parameters': [['n', prefix + 'Wide'], ['flag', 'Bool']],
                                   'result': prefix + 'Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class RecordBindings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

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

    def test_literal_recipes_and_fifteen_explicit_replays_preserve_original_values(self):
        self.assertEqual(len(self.cases['accepted']), 7)
        self.assertEqual(len(self.cases['refused']), 14)
        self.assertEqual(len(self.cases['behaviors']), 15)
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('source.vive', fixture(row, self.cases))
        for row in self.cases['behaviors']:
            location, identity = row['reused_from'].split('#')
            old = json.loads((ROOT / location).read_text())['behaviors']
            prior = next(item for item in old if item['id'] == identity)
            for key in ('inputs', 'expected', 'first_failure', 'ordering_observation'):
                self.assertEqual(row.get(key), prior.get(key))
        self.assertEqual(self.cases['abi']['word_inputs'], 2)
        self.assertEqual(self.cases['abi']['word_outputs'], 1)

    def test_all_forms_preserve_exact_public_scalar_api(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                self.assertEqual(checked.api('run'), expected_api(row['id']))
                self.assertNotIn('records', checked.api('run'))
                self.assertEqual(set(checked.resources), set())

    def test_both_emitters_preserve_standalone_or_linked_module_maps(self):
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
                        # Pure values/maps are not runtime helper-call counters.

    def test_bindings_context_closes_ordered_scalar_and_child_record_types(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                view = context.describe(checked, 'run', dependencies=True)
                if row['id'] == 'P02-child-record-bindings':
                    records = {'Leaf': [['value', 'Count'], ['ready', 'Bool']],
                               'Bundle': [['item', 'Leaf'], ['bonus', 'Count']]}
                    domains = {'Wide': [0, 63], 'Count': [0, 17]}
                elif row['id'] == 'P03-imported-public-call-rhs':
                    records = {'shapes.Pair': [['left', 'shapes.Count'], ['ready', 'Bool']],
                               'shapes.Bundle': [['item', 'shapes.Pair'], ['bonus', 'shapes.Count']]}
                    domains = {'shapes.Wide': [0, 63], 'shapes.Count': [0, 17]}
                else:
                    records = {'Pair': [['left', 'Count'], ['ready', 'Bool']]}
                    if row['id'] == 'P04-one-field-record':
                        records['Box'] = [['item', 'Pair']]
                    domains = {'Wide': [0, 63], 'Count': [0, 17]}
                self.assertEqual(view['records'], records)
                self.assertEqual(view['domains'], domains)
                self.assertIsInstance(json.dumps(view), str)

    def test_arity_duplicate_scope_nominal_and_excluded_forms_refuse(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            self.assertGreaterEqual(caught.exception.token.line, 1)
            self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_optional_multifield_trailing_comma_preserves_emitted_behavior(self):
        with self.checked(fixture(self.case('P01-scalar-bindings'), self.cases)) as ordinary:
            with self.checked(fixture(self.case('P05-multifield-trailing-comma'), self.cases)) as trailing:
                self.assertEqual(ordinary.api('run'), trailing.api('run'))
                for strategy in ('inline', 'shared'):
                    def emit(checked):
                        return (Emitter(checked).program_export('run') if strategy == 'inline'
                                else emit_shared(checked, 'run'))
                    left, left_map = emit(ordinary)
                    right, right_map = emit(trailing)
                    self.assertEqual(left, right)
                    normalize = lambda rows: [(row['core_line'], row.get('source')) for row in rows]
                    self.assertEqual(normalize(left_map), normalize(right_map))


if __name__ == '__main__':
    unittest.main()
