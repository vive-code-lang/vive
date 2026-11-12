"""Independent private-record module checks; compiler execution unrun by author.

No provider/Core/native calls belong in these Source-only tests.
"""
from contextlib import contextmanager
from dataclasses import replace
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
PACKET = ROOT / 'surface/tests/records/modules'
PRIOR = ROOT / 'surface/tests/records'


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


def expected_run_api():
    value = {'profile': 'scalar-0', 'module': 'application',
             'domains': {'alpha.Wide': [0, 63]},
             'functions': {'run': {'parameters': [['n', 'alpha.Wide'], ['flag', 'Bool']],
                                   'result': 'alpha.Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class RecordModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

    def setUp(self):
        original_popen = subprocess.Popen

        def source_process(argv, *args, **kwargs):
            # Public source revisions use Git's ordinary blob identity. Permit
            # that exact read-only helper; Core/provider/native tools stay banned.
            if argv != ['git', 'hash-object', '--no-filters', '--stdin']:
                raise AssertionError('Source-only test launched a non-Git process')
            return original_popen(argv, *args, **kwargs)

        guard = patch.object(subprocess, 'Popen', side_effect=source_process)
        guard.start()
        self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            yield load(root / 'source.vive'), root

    def case(self, identity):
        return next(row for row in self.cases['accepted'] if row['id'] == identity)

    def test_literal_recipes_and_reused_behavior_oracles_remain_explicit(self):
        self.assertEqual(len(self.cases['accepted']), 4)
        self.assertEqual(len(self.cases['refused']), 4)
        self.assertEqual(len(self.cases['behaviors']), 12)
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            files = fixture(row, self.cases)
            self.assertIn('source.vive', files)
            self.assertIn('alpha.vive', files)
        original = json.loads((PRIOR / 'CASES.json').read_text())['behaviors']
        for row in self.cases['behaviors']:
            identity = row['reused_from'].rsplit('#', 1)[1]
            old = next(item for item in original if item['id'] == identity)
            for key in ('inputs', 'expected', 'first_failure', 'ordering_observation'):
                self.assertEqual(row.get(key), old.get(key))
            self.assertIn(row['accepted'], {item['id'] for item in self.cases['accepted']})
        self.assertEqual(self.cases['abi']['word_outputs'], 1)

    def test_public_wrappers_admit_exact_scalar_api_and_both_emission_maps(self):
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.checked(files) as (checked, _):
                self.assertEqual(checked.api(), expected_run_api())
                self.assertEqual(checked.api('run'), expected_run_api())
                self.assertNotIn('records', checked.api())
                self.assertEqual(set(checked.resources), set())
                self.assertEqual(set(checked.module_sources), set(files))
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
                                source = Path(position['source'])
                                self.assertFalse(source.is_absolute())
                                self.assertEqual(source.parent, Path('.'))
                                self.assertIn(source.as_posix(), files)
                                sources.add(source.as_posix())
                        self.assertEqual(sources, set(files))

    def test_private_type_constructor_helper_and_scalar_projection_refuse(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            self.assertIsNotNone(caught.exception.token.source)
            self.assertEqual(Path(caught.exception.token.source).name, row['file'])

    def test_same_spelled_private_records_keep_qualified_helper_contexts(self):
        files = fixture(self.case('P04-three-module-private-pair-collision'), self.cases)
        with self.checked(files) as (checked, _):
            for name, domain, fields in (
                    ('alpha', 'Count', [['left', 'alpha.Count'], ['ready', 'Bool']]),
                    ('beta', 'Span', [['amount', 'beta.Span'], ['flip', 'Bool']])):
                with self.subTest(module=name):
                    view = context.describe(checked, name + '.echo')
                    self.assertEqual(view['records'], {name + '.Pair': fields})
                    self.assertEqual(view['domains'], {name + '.' + domain: [0, 17]})
                    self.assertEqual(set(view['functions']), {name + '.echo'})
                    self.assertEqual(view['functions'][name + '.echo']['parameters'], [['value', name + '.Pair']])
                    self.assertEqual(view['functions'][name + '.echo']['result'], name + '.Pair')
                    self.assertIsInstance(json.dumps(view), str)

    def test_expanded_context_closes_qualified_record_and_guard_dependencies(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as (checked, _):
                view = context.describe(checked, 'run', dependencies=True)
                domains = {'alpha.Wide': [0, 63], 'alpha.Count': [0, 17]}
                functions = {'run', 'alpha.run', 'alpha.echo'}
                if row['id'] == 'P03-four-field-library':
                    records = {'alpha.Quad': [['left', 'alpha.Count'], ['ready', 'Bool'],
                                              ['bonus', 'alpha.Count'], ['live', 'Bool']]}
                else:
                    records = {'alpha.Pair': [['left', 'alpha.Count'], ['ready', 'Bool']]}
                if row['id'] == 'P02-guard-library':
                    domains['alpha.Tiny'] = [0, 0]
                    functions.add('alpha.checked_ready')
                if row['id'] == 'P04-three-module-private-pair-collision':
                    records['beta.Pair'] = [['amount', 'beta.Span'], ['flip', 'Bool']]
                    domains.update({'beta.Wide': [0, 63], 'beta.Span': [0, 17]})
                    functions.update({'beta.run', 'beta.echo'})
                self.assertEqual(view['records'], records)
                self.assertEqual(view['domains'], domains)
                self.assertEqual(set(view['functions']), functions)
                self.assertNotIn('alpha.Unused', view['records'])
                self.assertNotIn('beta.Unused', view['records'])
                self.assertIsInstance(json.dumps(view), str)

    def test_record_declaration_edit_changes_whole_module_source_revision(self):
        files = fixture(self.case('P01-private-record-library'), self.cases)
        edit = self.cases['revision_edit']
        with self.checked(files) as (old, root):
            path = root / 'source.vive'
            entry_bytes = path.read_bytes()
            before = context.inspect(path, 'run', dependencies=True)
            target = root / edit['file']
            text = target.read_text()
            old_fragment, new_fragment = edit['replace_once']
            self.assertEqual(text.count(old_fragment), 1)
            target.write_text(text.replace(old_fragment, new_fragment))
            self.assertFalse(old.module_graph.unchanged())
            after = context.inspect(path, 'run', dependencies=True)
            fresh = load(path)
            self.assertEqual(path.read_bytes(), entry_bytes)
            self.assertNotEqual(before['revision'], after['revision'])
            self.assertNotEqual(old.module_sources['alpha.vive'], fresh.module_sources['alpha.vive'])
            self.assertEqual(fresh.api(), old.api())
            self.assertEqual(before['records'], after['records'])
            self.assertEqual(before['domains'], after['domains'])


class RecordModuleAuthority(unittest.TestCase):
    """Informed recheck controls, separate from the frozen behavior packet."""

    def linked(self):
        from surface.compiler.checking import Checked
        cases = json.loads((PACKET / 'CASES.json').read_text())
        files = fixture(cases['accepted'][0], cases)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            with patch('surface.compiler.modules.Checked', wraps=Checked) as checking:
                load(root / 'source.vive')
            return files['source.vive'], checking.call_args.kwargs['parsed']

    def test_complete_partition_retains_unused_private_records(self):
        source, parsed = self.linked()
        self.assertEqual(set(parsed.records), {'alpha.Pair', 'alpha.Unused'})
        declared = set().union(*(part.records for part in parsed.count_authority))
        self.assertEqual(declared, set(parsed.records))
        self.assertEqual(set(parsed.declaration_tokens), set(parsed.records))

    def test_omitted_or_wrong_nominal_record_cannot_reuse_linked_approval(self):
        from surface.compiler.checking import Checked
        for intervention in ('omitted', 'wrong-nominal'):
            with self.subTest(intervention=intervention):
                source, parsed = self.linked()
                if intervention == 'omitted':
                    parsed.count_authority = tuple(replace(part,
                        records=part.records - {'alpha.Unused'}) for part in parsed.count_authority)
                else:
                    parsed.records['alpha.Unused'] = parsed.records['alpha.Pair']
                with self.assertRaises(Diagnostic) as caught:
                    Checked(source, parsed=parsed)
                self.assertEqual(caught.exception.code, 'S_RESOURCE')
                self.assertIn('partition every current declaration', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
