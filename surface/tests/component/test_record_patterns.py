"""Independent record-payload pattern controls; no compiler execution by author.

Primary Source/manual packet frozen afd540988. Separate informed using controls
were requested after literal review, before implementation feedback.
"""
from contextlib import contextmanager
from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/records/patterns'
INFORMED = PACKET / 'informed-using'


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


def scalar_api(module):
    value = {'profile': 'scalar-0', 'module': module, 'domains': {'Wide': [0, 255]},
             'functions': {'run': {'parameters': [['n', 'Wide'], ['flag', 'Bool']], 'result': 'Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


CONTEXTS = {
    'ok': {'module': 'pattern_ok', 'result': 'Result[Pair,Code]',
           'records': {'Pair': [['left', 'Count'], ['ready', 'Bool']]},
           'domains': {'Wide': [0, 255], 'Count': [0, 17], 'Code': [0, 0]}, 'sums': {}},
    'error': {'module': 'pattern_error', 'result': 'Result[Count,Fault]',
              'records': {'Fault': [['code', 'Code'], ['at', 'At'], ['retry', 'Bool']]},
              'domains': {'Wide': [0, 255], 'Count': [0, 17], 'At': [0, 3], 'Code': [0, 0]}, 'sums': {}},
    'named': {'module': 'pattern_named', 'result': 'Reply',
              'records': {'Left': [['left', 'Count'], ['ready', 'Bool']],
                          'Right': [['left', 'Count'], ['ready', 'Bool']]},
              'domains': {'Wide': [0, 255], 'Count': [0, 17], 'Mark': [0, 3], 'Code': [0, 0]},
              'sums': {'Reply': [['Produced', ['Mark', 'Left', 'Bool']],
                                 ['Compared', ['Left', 'Right']], ['Refused', ['Code']]]}},
}


class RecordPatterns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

    def setUp(self):
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only test launched a process'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, files, library=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, source in files.items():
                (root / name).write_text(source)
            yield load(root / 'source.vive', library)

    def assert_emitters(self, checked, standalone=True):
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
                    if standalone:
                        self.assertIsNone(position.get('source'))

    def test_sixteen_literal_value_and_guard_oracles_and_ten_recipes_stay_frozen(self):
        self.assertEqual(len(self.cases['accepted']), 6)
        self.assertEqual(len(self.cases['refused']), 10)
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [8, 50, None, 8, 50, None, 60, 73, 60, 73, 20, None, 81, 140, 81, 140])
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('source.vive', fixture(row, self.cases))
        for row in self.cases['behaviors']:
            if row['expected']['status'] == 'trap':
                self.assertEqual(row['expected']['physical_output'], 987654321)
        self.assertEqual(self.cases['pairs'], [['ok-binding', 'ok-match'], ['error-binding', 'error-match'],
                                              ['named-binding', 'named-match']])
        # Runtime observation is Root-owned; these Source checks do not count calls.

    def test_pattern_and_match_programs_keep_identical_scalar_native_contracts(self):
        for row in self.cases['accepted']:
            expected = CONTEXTS[row['id'].split('-')[0]]
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                self.assertEqual(checked.api('run'), scalar_api(expected['module']))
                self.assertNotIn('records', checked.api('run'))
                self.assertNotIn('sums', checked.api('run'))
                self.assertEqual(set(checked.api()['functions']), {'run'})
                self.assertFalse(checked.api('run')['functions']['run'].get('surface_only', False))
                self.assertIsInstance(json.dumps(checked.api()), str)

    def test_both_lowerers_keep_bounded_standalone_correspondence(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                self.assert_emitters(checked)

    def test_context_retains_nominal_record_payloads_and_logical_field_order(self):
        for row in self.cases['accepted']:
            expected = CONTEXTS[row['id'].split('-')[0]]
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                view = context.describe(checked, 'make')
                self.assertEqual(view['functions']['make']['parameters'], [['n', 'Wide'], ['flag', 'Bool']])
                self.assertEqual(view['functions']['make']['result'], expected['result'])
                self.assertEqual(view['records'], expected['records'])
                self.assertEqual(view['domains'], expected['domains'])
                self.assertEqual(view.get('sums', {}), expected['sums'])
                expanded = context.describe(checked, 'run', dependencies=True)
                self.assertEqual(expanded['records'], expected['records'])
                self.assertEqual(expanded['domains'], expected['domains'])
                self.assertEqual(expanded.get('sums', {}), expected['sums'])
                self.assertIsInstance(json.dumps(expanded), str)

    def test_precise_terminal_scope_arity_and_nominal_refusals(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            self.assertGreaterEqual(caught.exception.token.line, 1)
            self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_loop_exit_and_repeated_copyable_discard_controls_are_admitted(self):
        for row in self.cases['source_controls']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as checked:
                self.assert_emitters(checked)
                self.assertEqual(checked.api('run')['functions']['run']['result'], 'Wide')

    def test_historical_record_pattern_exclusions_are_deliberate_source_adoptions(self):
        for adoption in self.cases['adoptions']:
            path = ROOT / adoption['cases']
            cases = json.loads(path.read_text())
            row = next(r for r in cases['refused'] if r['id'] == adoption['id'])
            self.assertEqual(row['expected']['code'], adoption['old_code'])
            self.assertEqual(adoption['old_code'], 'S_UNSUPPORTED')
            with self.subTest(adoption=adoption['id']), self.checked(fixture(row, cases, path.parent)) as checked:
                self.assert_emitters(checked)
        # Retained CASES predictions are never rewritten as new blind inputs.

    def test_informed_pattern_record_anchors_exact_private_input_inference(self):
        products = []
        for name in ('explicit', 'inferred'):
            files = {'source.vive': (PACKET / 'informed-inference' / (name + '.vive')).read_text()}
            with self.checked(files) as checked:
                self.assertEqual(checked.functions['read'].parameter_types[0].root().name,
                                 checked.records['Pair'])
                products.append((Emitter(checked).program_export('run')[0],
                                 emit_shared(checked, 'run')[0]))
        self.assertEqual(products[0], products[1])

    def test_separately_informed_using_fence_depends_on_actual_payload(self):
        controls = json.loads((INFORMED / 'CASES.json').read_text())
        provider = controls['provider']
        receipt = json.loads(gzip.decompress((ROOT / provider['capture']).read_bytes()))
        metadata = json.loads(next(row['stdout'] for row in receipt['commands']
                                   if row['label'] == provider['command_label']))[provider['json_field']]
        for row in controls['cases']:
            library = CoreLibrary(ROOT / provider['core_library'], deepcopy(metadata))
            files = {'source.vive': (INFORMED / row['source']).read_text()}
            if row['expected'] == 'admitted':
                with self.subTest(case=row['id']), self.checked(files, library) as checked:
                    self.assert_emitters(checked, standalone=False)
            else:
                with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                    with self.checked(files, library):
                        pass
                self.assertEqual(caught.exception.code, 'S_SCOPE')
        # Retained metadata only; provider/native execution is not performed.


if __name__ == '__main__':
    unittest.main()
