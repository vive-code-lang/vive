"""Independent exact private record-input inference checks; author execution unrun.

Sources and reused values were frozen before implementation.
"""
from contextlib import contextmanager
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
PACKET = ROOT / 'surface/tests/records/inference'


def fixture(row):
    if 'source_text' in row:
        return {'source.vive': row['source_text']}
    return {name: (PACKET / source).read_text() for name, source in row['files'].items()}


def canonical_input(checked, name):
    nominal = checked.functions[name].parameter_types[0].root().name
    return getattr(nominal, 'name', nominal)


class RecordInputInference(unittest.TestCase):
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

    def assert_refused(self, identity):
        row = next(row for row in self.cases['refused'] if row['id'] == identity)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(fixture(row)):
                pass
        self.assertEqual(caught.exception.code, row['expected']['code'])
        self.assertGreaterEqual(caught.exception.token.line, 1)
        self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_explicit_inferred_editions_remove_only_private_input_annotations(self):
        for explicit_id, inferred_id in self.cases['pairs']:
            explicit = fixture(self.case(explicit_id))
            inferred = fixture(self.case(inferred_id))
            self.assertEqual(set(explicit), set(inferred))
            for name, source in explicit.items():
                self.assertEqual(inferred[name], source.replace('value:Pair', 'value').replace('value:Bundle', 'value'))
        self.assertEqual(len(self.cases['behaviors']), 7)
        for row in self.cases['behaviors']:
            location, identity = row['reused_from'].split('#')
            prior = json.loads((ROOT / location).read_text())['behaviors']
            old = next(item for item in prior if item['id'] == identity)
            self.assertEqual(row['inputs'], old['inputs'])
            self.assertEqual(row['expected'], old['expected'])
        legacy = json.loads((ROOT / 'surface/tests/inference/outcomes/cases.json').read_text())['rejected']
        for row in self.cases['refused']:
            if 'reused_from' in row:
                identity = row['reused_from'].split('#')[1]
                old = next(item for item in legacy if item['id'] == identity)
                self.assertEqual(row['source_text'], old['source'])
                self.assertEqual(row['expected']['code'], old['diagnostic'])

    def test_exact_canonical_inputs_and_scalar_apis_match_explicit_editions(self):
        for explicit_id, inferred_id in self.cases['pairs']:
            group = 'nested' if 'nested' in explicit_id else 'module' if 'module' in explicit_id else 'scalar'
            expected = self.cases['exact_context'][group]
            with self.subTest(pair=group), self.checked(fixture(self.case(explicit_id))) as explicit:
                with self.checked(fixture(self.case(inferred_id))) as inferred:
                    self.assertEqual(explicit.api(), inferred.api())
                    self.assertEqual(explicit.api('run'), inferred.api('run'))
                    prefix = 'alpha.' if group == 'module' else ''
                    self.assertEqual(inferred.api('run')['functions']['run'], {
                        'parameters': [['n', prefix + 'Wide'], ['flag', 'Bool']], 'result': prefix + 'Wide'})
                    self.assertEqual(inferred.api('run')['domains'], {prefix + 'Wide': [0, 63]})
                    for name, parameters in expected.items():
                        self.assertEqual(canonical_input(explicit, name), parameters[0])
                        self.assertEqual(canonical_input(inferred, name), parameters[0])

    def test_explicit_and_inferred_emissions_match_with_structural_source_maps(self):
        for explicit_id, inferred_id in self.cases['pairs']:
            left_files, right_files = fixture(self.case(explicit_id)), fixture(self.case(inferred_id))
            with self.subTest(pair=explicit_id), self.checked(left_files) as explicit:
                with self.checked(right_files) as inferred:
                    for strategy in ('inline', 'shared'):
                        with self.subTest(strategy=strategy):
                            def emit(checked):
                                return (Emitter(checked).program_export('run') if strategy == 'inline'
                                        else emit_shared(checked, 'run'))
                            left, left_map = emit(explicit)
                            right, right_map = emit(inferred)
                            self.assertEqual(left, right)
                            for core, mapping, files in ((left, left_map, left_files), (right, right_map, right_files)):
                                self.assertTrue(mapping)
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
                            # Source columns/lines can legitimately move when an
                            # annotation is removed. Preserve Core correspondence
                            # and logical source identity, not old byte locations.
                            normalize = lambda rows: [(row['core_line'], row.get('source')) for row in rows]
                            self.assertEqual(normalize(left_map), normalize(right_map))

    def test_context_reports_resolved_nominals_and_same_closed_record_contracts(self):
        for explicit_id, inferred_id in self.cases['pairs']:
            group = 'nested' if 'nested' in explicit_id else 'module' if 'module' in explicit_id else 'scalar'
            with self.subTest(pair=group), self.checked(fixture(self.case(explicit_id))) as explicit:
                with self.checked(fixture(self.case(inferred_id))) as inferred:
                    for name, parameters in self.cases['exact_context'][group].items():
                        left, right = context.describe(explicit, name), context.describe(inferred, name)
                        self.assertEqual(right['functions'][name]['parameters'], [['value', parameters[0]]])
                        self.assertEqual(left['functions'][name]['parameters'], right['functions'][name]['parameters'])
                        self.assertEqual(left['functions'][name]['result'], right['functions'][name]['result'])
                        self.assertEqual(left['records'], right['records'])
                        self.assertEqual(left['domains'], right['domains'])
                        self.assertIsInstance(json.dumps(right), str)

    def test_return_local_and_call_facts_resolve_unused_and_used_private_inputs(self):
        with self.checked(fixture(self.case('P07-exact-anchors'))) as checked:
            for name, parameters in self.cases['exact_context']['anchors'].items():
                self.assertEqual(canonical_input(checked, name), parameters[0])
                view = context.describe(checked, name)
                self.assertEqual(view['functions'][name]['parameters'], [['value', 'Pair']])
                self.assertEqual(view['records'], {'Pair': [['left', 'Count'], ['ready', 'Bool']]})
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')

    def test_projection_only_ambiguity_does_not_choose_a_record_shape(self):
        self.assert_refused('N01-unused-ambiguous-record')
        # Separate informed control: calls supply exact Pair first; an absent
        # field is then a real type error, not unresolved-input inference.
        text = (PACKET / 'anchors.vive').read_text()
        fragment = 'calls_only(value)->Count { return value.left; }'
        self.assertEqual(text.count(fragment), 1)
        text = text.replace(fragment, 'calls_only(value)->Count { return value.absent; }')
        with self.assertRaises(Diagnostic) as caught:
            with self.checked({'source.vive': text}):
                pass
        self.assertEqual(caught.exception.code, 'S_TYPE')

    def test_conflicting_exact_nominals_refuse_in_either_function_order(self):
        for identity in ('N02-nominal-conflict-first', 'N03-nominal-conflict-last'):
            with self.subTest(case=identity):
                self.assert_refused(identity)

    def test_public_core_prototype_and_owner_boundaries_remain_explicit(self):
        for identity in ('N04-public-stays-explicit', 'N05-prototype-stays-explicit', 'N06-owner-mode-not-inferred'):
            with self.subTest(case=identity):
                self.assert_refused(identity)


    def test_informed_assignment_alone_cannot_invent_private_entry_contract(self):
        baseline = fixture(self.case('P02-scalar-inferred'))
        altered = dict(baseline)
        altered['source.vive'] += (
            '\nassignment_only(value)->Count { value=Pair(0,false); return 0; }\n')
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(altered):
                pass
        self.assertEqual(caught.exception.code, 'S_INFERENCE')
        # Existing echo has an exact Pair contract from calls/explicit return,
        # so reassigning its local parameter remains an admitted snapshot.
        with self.checked(baseline) as checked:
            self.assertEqual(canonical_input(checked, 'echo'), 'Pair')
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')



if __name__ == '__main__':
    unittest.main()
