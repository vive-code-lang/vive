"""Independent private mixed named-outcome controls; author execution unrun.

Manual values precede implementation; the harness author did not inspect it.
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
PACKET = ROOT / 'surface/tests/records/outcomes/mixed'


def fixture(row, cases, packet=PACKET):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (packet / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        for old, new in recipe.get('replace_once', []):
            if files[recipe['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[recipe['file']] = files[recipe['file']].replace(old, new)
        files[recipe['file']] += recipe.get('append', '')
    return files


def selected_scalar_api():
    value = {'profile': 'scalar-0', 'module': 'mixed_reply', 'domains': {'Wide': [0, 255]},
             'functions': {'run': {'parameters': [['n', 'Wide'], ['flag', 'Bool']], 'result': 'Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class MixedRecordOutcomes(unittest.TestCase):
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

    def test_manual_values_recipes_and_logical_arity_are_independent_of_flat_width(self):
        self.assertEqual(len(self.cases['accepted']), 1)
        self.assertEqual(len(self.cases['refused']), 10)
        self.assertEqual([row['expected']['value'] for row in self.cases['behaviors']],
                         [1, 10, 22, 37, 41, 54, 57, 88, 89, 122, 126, 163, 165, 10, None, 1, None])
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('source.vive', fixture(row, self.cases))
        widths = {'Small': 1, 'Mark': 1, 'Code': 1, 'Bool': 1, 'Pair': 2}
        alternatives = self.cases['logical_payloads']['Reply']
        self.assertTrue(all(len(fields) <= 3 for _, fields in alternatives))
        flat = {name: sum(widths[field] for field in fields) for name, fields in alternatives}
        self.assertEqual(flat['Produced'], 4)
        self.assertEqual(flat['Compared'], 4)
        self.assertEqual(flat['Trio'], 5)
        self.assertEqual(max(flat.values()), 5)
        for row in self.cases['behaviors']:
            if row['expected']['status'] == 'trap':
                self.assertEqual(row['expected']['physical_output'], 987654321)

    def test_private_mixed_values_preserve_public_scalar_api_and_exact_input_facts(self):
        with self.checked(fixture(self.cases['accepted'][0], self.cases)) as checked:
            self.assertEqual(checked.api('run'), selected_scalar_api())
            self.assertNotIn('sums', checked.api('run'))
            self.assertNotIn('records', checked.api('run'))
            default = checked.api()
            self.assertEqual(set(default['functions']), {'run'})
            self.assertNotIn('Reply', default.get('sums', {}))
            self.assertEqual(set(checked.resources), set())
            for name in ('relay', 'score'):
                self.assertEqual(str(checked.functions[name].parameter_types[0].root().name), 'Reply')
            self.assertIsInstance(json.dumps(default), str)

    def test_both_lowerers_preserve_valid_standalone_source_correspondence(self):
        with self.checked(fixture(self.cases['accepted'][0], self.cases)) as checked:
            for strategy in ('inline', 'shared'):
                with self.subTest(strategy=strategy):
                    core, mapping = (Emitter(checked).program_export('run') if strategy == 'inline'
                                     else emit_shared(checked, 'run'))
                    self.assertTrue(core)
                    self.assertTrue(mapping)
                    for position in mapping:
                        self.assertIs(type(position['core_line']), int)
                        self.assertGreaterEqual(position['core_line'], 1)
                        self.assertLessEqual(position['core_line'], len(core.splitlines()))
                        self.assertGreaterEqual(position['line'], 1)
                        self.assertGreaterEqual(position['column'], 1)
                        self.assertIsNone(position.get('source'))

    def test_context_retains_logical_record_fields_and_recursive_numeric_closure(self):
        with self.checked(fixture(self.cases['accepted'][0], self.cases)) as checked:
            view = context.describe(checked, 'pass')
            self.assertEqual(view['functions']['pass']['parameters'], [['value', 'Reply']])
            self.assertEqual(view['functions']['pass']['result'], 'Reply')
            self.assertEqual(view['sums'], self.cases['logical_payloads'])
            self.assertEqual(view['records'], self.cases['records'])
            self.assertEqual(view['domains'], {'Small': [0, 7], 'Mark': [0, 3], 'Code': [0, 0]})
            self.assertIsInstance(json.dumps(view), str)
            expanded = context.describe(checked, 'run', dependencies=True)
            self.assertEqual(expanded['sums'], self.cases['logical_payloads'])
            self.assertEqual(expanded['records'], self.cases['records'])
            self.assertEqual(expanded['domains'], {
                'Wide': [0, 255], 'Small': [0, 7], 'Mark': [0, 3], 'Code': [0, 0]})
            self.assertIsInstance(json.dumps(expanded), str)

    def test_precise_arity_nominal_and_profile_refusals_remain(self):
        for row in self.cases['refused']:
            if row['id'] == 'N07-public-mixed-deferred':
                # S-OUTCOME-011 separately adopts this public Source contract.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.checked(fixture(row, self.cases)) as declared:
                    self.assertTrue(any(name.rsplit('.', 1)[-1] == 'Reply' for name in declared.api()['sums']))
                continue
            if row['id'] == 'N06-record-error':
                # S-OUTCOME-012 explicitly adopts this copyable error contract.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.checked(fixture(row, self.cases)) as declared:
                    result = declared.functions['bad'].result
                    self.assertIn(result.err, declared.records)
                    self.assertEqual(result.width, 3)
                continue
            if row['id'] == 'N09-mixed-record-scalar-pattern':
                # S-OUTCOME-013 adopts exact copyable record payload patterns.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.checked(fixture(row, self.cases)) as declared:
                    Emitter(declared).program_export('run')
                    emit_shared(declared, 'run')
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            expected = row['expected']['code']
            if row['id'] == 'N02-match-logical-arity':
                # Preserve the original forecast; existing match errors use S_MATCH.
                self.assertEqual(expected, 'S_ARITY')
                expected = 'S_MATCH'
            self.assertEqual(caught.exception.code, expected)
            self.assertGreaterEqual(caught.exception.token.line, 1)
            self.assertGreaterEqual(caught.exception.token.column, 1)

        with self.assertRaises(Diagnostic) as caught:
            with self.checked({'source.vive': (PACKET / 'scalar-match-arity.vive').read_text()}):
                pass
        self.assertEqual(caught.exception.code, 'S_MATCH')
        self.assertIn('requires 2 payload bindings', caught.exception.message)

    def test_informed_nested_outcome_beside_record_stays_excluded(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        files['source.vive'] += '\nsum BadMixed { Next(Pair,Reply) }\n'
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(files):
                pass
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')
        self.assertIn('copyable scalar or record arms', caught.exception.message)

    def test_private_and_public_historical_adoptions_preserve_forecasts(self):
        private_packet = ROOT / 'surface/tests/records/outcomes'
        private = json.loads((private_packet / 'CASES.json').read_text())
        row = next(item for item in private['refused'] if item['id'] == 'N08-mixed-record-scalar-arm')
        self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
        with self.checked(fixture(row, private, private_packet)) as checked:
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')
        public_packet = ROOT / 'surface/tests/records/outcomes/public'
        public = json.loads((public_packet / 'CASES.json').read_text())
        row = next(item for item in public['refused'] if item['id'] == 'N07-mixed-record-arm')
        self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
        with self.checked(fixture(row, public, public_packet)) as checked:
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')
            self.assertTrue(any(name.endswith('Bad') for name in checked.sums))

    def test_informed_aggregate_width_guard_precedes_oversized_product_emission(self):
        limit = self.cases['informed_limit']
        self.assertEqual(limit['record_width'], 128)
        self.assertEqual(limit['logical_fields'], 3)
        self.assertEqual(limit['tag_plus_payload_width'], 385)
        self.assertEqual(limit['existing_generated_slot_budget'], 256)
        files = {'source.vive': (PACKET / limit['source']).read_text()}
        for strategy in ('inline', 'shared'):
            with self.subTest(strategy=strategy), self.assertRaises(Diagnostic) as caught:
                with self.checked(files) as checked:
                    if strategy == 'inline':
                        Emitter(checked).program_export('run')
                    else:
                        emit_shared(checked, 'run')
            self.assertEqual(caught.exception.code, limit['expected_code'])


if __name__ == '__main__':
    unittest.main()
