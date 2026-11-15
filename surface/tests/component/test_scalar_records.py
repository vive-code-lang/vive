"""Independent closed private scalar-record checks; execution unrun by author.

Source-only: no Core/provider/runtime calls.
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
PACKET = ROOT / 'surface/tests/records'


def fixture(row):
    text = (PACKET / row['source']).read_text()
    for old, new in row.get('replace_once', []):
        if text.count(old) != 1:
            raise ValueError('literal replacement must match once: ' + repr(old))
        text = text.replace(old, new)
    return text + row.get('append', '')


def expected_run_api(*, selected=False, four=False):
    value = {
        'profile': 'scalar-0', 'module': 'records_four' if four else 'records',
        'domains': {'Wide': [0, 63]},
        'functions': {'run': {
            'parameters': [['n', 'Wide'], ['flag', 'Bool']], 'result': 'Wide'}},
    }
    if not selected:
        value['domains']['Count'] = [0, 17]
        if not four:
            value['domains']['Tiny'] = [0, 0]
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class ScalarRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

    def setUp(self):
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only test launched a process'))
            guard.start()
            self.addCleanup(guard.stop)

    @contextmanager
    def checked(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            path.write_text(text)
            yield load(path)

    def assert_refused(self, identity):
        row = next(r for r in self.cases['refused'] if r['id'] == identity)
        expected = self.cases['diagnostic_code_adoption']['codes'][identity]
        if identity == 'N06-public-record-input':
            # Public Source records adopt the ordinary privacy diagnosis;
            # the original private Pair still rejects. Keep old CASES intact.
            expected = 'S_VISIBILITY'
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(fixture(row)):
                pass
        self.assertEqual(caught.exception.code, expected)
        # load() labels parse-time tokens with the logical source filename;
        # later standalone Checked diagnostics keep their existing None label.
        if identity in {'N03-duplicate-field', 'N05-field-assignment'}:
            self.assertEqual(caught.exception.token.source, 'source.vive')
        else:
            self.assertIsNone(caught.exception.token.source)
        self.assertGreaterEqual(caught.exception.token.line, 1)
        self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_literal_recipes_and_eleven_manual_oracles_remain_frozen(self):
        self.assertEqual(len(self.cases['behaviors']), 11)
        self.assertEqual(len(self.cases['refused']), 6)
        self.assertEqual([r['expected']['value'] for r in self.cases['behaviors']],
                         [0, 8, 7, 18, None, None, None, 1, 10, 12, 22])
        for row in [*self.cases['behaviors'], *self.cases['refused']]:
            self.assertTrue(fixture(row))
        for row in self.cases['behaviors']:
            expected = row['expected']
            self.assertEqual(expected['physical_output'],
                             987654321 if expected['status'] == 'trap' else expected['value'])
        # Guard-site forecasts are deliberately separate from native words.
        sites = {r['id']: r['first_failure'] for r in self.cases['behaviors'] if 'first_failure' in r}
        self.assertEqual(sites, {
            'B05-constructor-narrowing-trap': 'argument1 Count(n) in run',
            'B06-first-argument-precedes-second-guard': 'argument1 Count(n) in run; checked_ready must not begin',
            'B07-second-argument-guard': 'argument2 checked_ready -> Tiny(n), after successful Count(n)'})
        self.assertEqual(self.cases['abi']['word_outputs'], 1)

    def test_primary_and_guard_variant_admit_exact_scalar_public_api(self):
        for name in ('source.vive', 'argument-order.vive'):
            with self.subTest(source=name), self.checked((PACKET / name).read_text()) as checked:
                self.assertEqual(checked.api(), expected_run_api())
                self.assertEqual(checked.api('run'), expected_run_api(selected=True))
                self.assertEqual(set(checked.resources), set())

    def test_both_emitters_preserve_standalone_line_maps(self):
        for name in ('source.vive', 'argument-order.vive', 'four-fields.vive'):
            with self.subTest(source=name), self.checked((PACKET / name).read_text()) as checked:
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        core, mapping = (Emitter(checked).program_export('run') if strategy == 'inline'
                                         else emit_shared(checked, 'run'))
                        self.assertIsInstance(core, str)
                        self.assertTrue(core)
                        self.assertTrue(mapping)
                        for position in mapping:
                            self.assertIs(type(position['core_line']), int)
                            self.assertGreaterEqual(position['core_line'], 1)
                            self.assertLessEqual(position['core_line'], len(core.splitlines()))
                            self.assertGreaterEqual(position['line'], 1)
                            self.assertGreaterEqual(position['column'], 1)
                            self.assertIsNone(position.get('source'))
                        # No Core instruction spelling, representation, tag or
                        # heap-allocation guess is used as a semantic oracle.

    def test_nominality_and_constructor_arity_are_checked(self):
        for identity in ('N01-equal-shape-wrong-nominal', 'N02-constructor-arity'):
            with self.subTest(case=identity):
                self.assert_refused(identity)

    def test_duplicate_fields_and_unknown_projection_are_checked(self):
        for identity in ('N03-duplicate-field', 'N04-unknown-projection'):
            with self.subTest(case=identity):
                self.assert_refused(identity)

    def test_old_field_refusal_is_adopted_without_changing_frozen_packet(self):
        # S-RECORD-009 adds copyable field replacement. Preserve original N05
        # and its refusal receipt; the old private public boundary still fails.
        row = next(r for r in self.cases['refused'] if r['id'] == 'N05-field-assignment')
        with self.checked(fixture(row)) as checked:
            self.assertTrue(Emitter(checked).program_export('run')[0])
            self.assertTrue(emit_shared(checked, 'run')[0])
        self.assert_refused('N06-public-record-input')

    def test_private_record_helper_has_no_public_or_native_record_entry(self):
        with self.checked((PACKET / 'source.vive').read_text()) as checked:
            self.assertEqual(set(checked.api()['functions']), {'run'})
            for operation in (lambda: checked.api('echo'),
                              lambda: Emitter(checked).program_export('echo'),
                              lambda: emit_shared(checked, 'echo')):
                with self.assertRaises(Diagnostic) as caught:
                    operation()
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_four_fields_transport_through_private_helper_without_three_limit(self):
        with self.checked((PACKET / 'four-fields.vive').read_text()) as checked:
            self.assertEqual(checked.api(), expected_run_api(four=True))
            self.assertEqual(checked.api('run'), expected_run_api(selected=True, four=True))
            self.assertEqual(set(checked.resources), set())
            self.assertEqual(checked.api('run')['functions']['run'], {
                'parameters': [['n', 'Wide'], ['flag', 'Bool']], 'result': 'Wide'})
        # The record's four-field helper transport is Source-only; native run
        # still exposes exactly two scalar inputs and one scalar output.


    def test_private_helper_context_closes_record_fields_and_numeric_domains(self):
        with self.checked((PACKET / 'source.vive').read_text()) as checked:
            view = context.describe(checked, 'echo')
        self.assertEqual(view['records'], {'Pair': [['left', 'Count'], ['ready', 'Bool']]})
        self.assertEqual(view['domains'], {'Count': [0, 17]})
        self.assertEqual(set(view['functions']), {'echo'})
        self.assertEqual(view['functions']['echo']['parameters'], [['value', 'Pair']])
        self.assertEqual(view['functions']['echo']['result'], 'Pair')
        self.assertNotIn('Wide', view['domains'])
        self.assertNotIn('Tiny', view['domains'])
        self.assertIsInstance(json.dumps(view), str)

    def test_public_dependency_context_includes_record_and_guard_contracts(self):
        for name, with_guard in (('source.vive', False), ('argument-order.vive', True)):
            with self.subTest(source=name), self.checked((PACKET / name).read_text()) as checked:
                view = context.describe(checked, 'run', dependencies=True)
                expected_functions = {'run', 'echo'}
                expected_domains = {'Wide': [0, 63], 'Count': [0, 17]}
                if with_guard:
                    expected_functions.add('checked_ready')
                    expected_domains['Tiny'] = [0, 0]
                self.assertEqual(set(view['functions']), expected_functions)
                self.assertEqual(view['records'], {'Pair': [['left', 'Count'], ['ready', 'Bool']]})
                self.assertEqual(view['domains'], expected_domains)
                self.assertEqual(view['functions']['echo']['parameters'], [['value', 'Pair']])
                self.assertEqual(view['functions']['echo']['result'], 'Pair')
                self.assertIsInstance(json.dumps(view), str)



if __name__ == '__main__':
    unittest.main()
