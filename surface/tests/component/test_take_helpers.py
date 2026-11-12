"""Independent private ordinary take-helper expectations; execution unrun.

Captured historical X3 declarations only. No Core/provider/native processes.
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

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/resources/take-helpers'
RECEIPT = ROOT / 'docs/research/results/surface-count-resource/prerequisites.json.gz'
ADDITIVE = PACKET / 'additive'


def fixture(row):
    text = (PACKET / row['source']).read_text()
    for old, new in row.get('replace_once', []):
        if text.count(old) != 1:
            raise ValueError('literal replacement must match once: ' + repr(old))
        text = text.replace(old, new)
    return {'source.vive': text + row.get('append', '')}


def expected_run_api(*, selected=False):
    payload = ['Item', 'Done', 'Done']
    value = {
        'profile': 'scalar-0', 'module': 'application',
        'domains': {'Count': [0, 17], 'Item': [0, 63], 'Done': [0, 0]},
        'functions': {'run': {
            'parameters': [['count', 'Count'], ['seed', 'Item'],
                           ['capacity', 'Count'], ['guard', 'Bool']],
            'result': 'Report'}},
        'sums': {'Report': [['Complete', payload], ['OpenRefused', []],
                                      ['Refused', payload], ['ReleaseRefused', payload]]},
    }
    if not selected:
        value['domains'].update({'Code': [0, 0], 'Empty': [0, 0], 'Tiny': [0, 0]})
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class TakeHelpers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())
        receipt = json.loads(gzip.decompress(RECEIPT.read_bytes()))
        rows = [row for row in receipt['commands'] if row['label'] == 'X3-provider-snapshot']
        if len(rows) != 1:
            raise ValueError('one captured X3 snapshot required')
        cls.interface = json.loads(rows[0]['stdout'])['interface']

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
            library = CoreLibrary.for_source(ROOT / 'core/std/owned_vector.vive', deepcopy(self.interface))
            yield load(root / 'source.vive', library), root

    def assert_refused(self, identity):
        row = next(item for item in self.cases['refused'] if item['id'] == identity)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(fixture(row)):
                pass
        self.assertEqual(caught.exception.code, row['expected']['code'])
        if 'message_contains' in row['expected']:
            self.assertIn(row['expected']['message_contains'], caught.exception.message)
        self.assertIsNone(caught.exception.token.source)
        self.assertGreaterEqual(caught.exception.token.line, 1)
        self.assertGreaterEqual(caught.exception.token.column, 1)

    def test_literal_recipes_and_eight_independent_history_expectations(self):
        self.assertEqual(len(self.cases['accepted']), 4)
        self.assertEqual(len(self.cases['refused']), 5)
        self.assertEqual(len(self.cases['runtime']), 8)
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            text = fixture(row)['source.vive']
            self.assertNotIn('for ', text)
            self.assertNotIn('using keep', text)
        self.assertEqual([r['native']['words'] for r in self.cases['runtime']],
                         [[0, 0, 0, 0], [0, 7, 0, 0], [2, 0, 0, 0], [1, 0, 0, 0],
                          [], [], [], [2, 7, 0, 0]])
        for row in self.cases['runtime'][4:7]:
            self.assertEqual(row['physical_outputs'], [987654321, 987654322, 987654323, 987654324])
            self.assertEqual(row['native']['successful_allocations'], 1)
            self.assertEqual(row['native']['released_blocks'], 1)
        # These are independent frozen runtime values, not Source test results.

    def test_all_four_consuming_helpers_admit_with_exact_scalar_run_api(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row)) as (checked, _):
                self.assertEqual(checked.api(), expected_run_api())
                self.assertEqual(checked.api('run'), expected_run_api(selected=True))
                self.assertEqual(checked.functions['finish'].modes, {'owner': 'take'})
                self.assertFalse(checked.count_resource_profile)

    def test_existing_prototypes_and_selected_finalizer_keep_their_identity(self):
        with self.checked(fixture(self.cases['accepted'][0])) as (checked, _):
            self.assertEqual(set(checked.resources), {'Numbers'})
            self.assertEqual(checked.resources['Numbers'].text, 'discard')
            for name in ('release', 'discard'):
                self.assertEqual(checked.externals[name].nominal, 'Numbers')
                self.assertEqual(checked.externals[name].procedure, 'vector_drop<word>')
            self.assertEqual(checked.functions['push'].modes, {'owner': 'edit'})
            self.assertNotIn('finish', checked.api()['functions'])
            self.assertNotIn('resources', checked.api())

    def test_both_emitters_preserve_provider_calls_and_executable_source_map(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row)) as (checked, _):
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        text, mapping = (Emitter(checked).program_export('run') if strategy == 'inline'
                                         else emit_shared(checked, 'run'))
                        self.assertIn(':buffer<word>', text)
                        for operation in ('vector_init', 'vector_push', 'vector_pop', 'vector_drop'):
                            self.assertIn('call ' + operation + '<word> ', text)
                        self.assertTrue(mapping)
                        sources = set()
                        for position in mapping:
                            self.assertIs(type(position['core_line']), int)
                            self.assertGreaterEqual(position['core_line'], 1)
                            self.assertLessEqual(position['core_line'], len(text.splitlines()))
                            self.assertGreaterEqual(position['line'], 1)
                            self.assertGreaterEqual(position['column'], 1)
                            # Standalone Checked has no module-graph file labels.
                            self.assertIsNone(position.get('source'))
                        self.assertEqual(sources, set())

    def test_private_consuming_helper_is_not_native_owner_transport(self):
        with self.checked(fixture(self.cases['accepted'][0])) as (checked, _):
            for emit in (lambda: Emitter(checked).program_export('finish'), lambda: emit_shared(checked, 'finish')):
                with self.assertRaises(Diagnostic) as caught:
                    emit()
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_return_without_settlement_refuses_including_error_zero(self):
        self.assert_refused('N01-return-with-live-input')

    def test_duplicate_helper_settlement_refuses(self):
        self.assert_refused('N02-duplicate-settlement')

    def test_caller_cannot_reuse_owner_after_consuming_call(self):
        self.assert_refused('N03-caller-use-after-consuming-call')

    def test_equal_provider_layout_does_not_erase_source_nominality(self):
        self.assert_refused('N04-wrong-source-nominal')

    def test_unused_invalid_body_is_still_checked(self):
        self.assert_refused('N05-unused-invalid-helper-body')


    def test_post_freeze_older_prefix_owner_survives_newer_consuming_helper(self):
        source = (ADDITIVE / 'owner-prefix.vive').read_text()
        cases = json.loads((ADDITIVE / 'CASES.json').read_text())
        for row in (cases['runtime'][0], cases['runtime'][2]):
            text = source
            for old, new in row['replace_once']:
                self.assertEqual(text.count(old), 1)
                text = text.replace(old, new)
            with self.subTest(case=row['id']), self.checked({'source.vive': text}) as (checked, _):
                self.assertEqual(checked.functions['finish'].modes, {'owner': 'take'})
                self.assertEqual(checked.api('run')['domains']['Total'], [0, 126])
                for emit in (lambda: Emitter(checked).program_export('run'), lambda: emit_shared(checked, 'run')):
                    core, mapping = emit()
                    self.assertIn('call vector_drop<word> ', core)
                    self.assertTrue(mapping)
        self.assertEqual([row['native']['words'] for row in cases['runtime']],
                         [[0, 14, 0, 0], [2, 7, 0, 0], []])

    def test_post_freeze_imported_public_take_body_refuses_with_public_resource(self):
        files = {'source.vive': (ADDITIVE / 'import-public-take.vive').read_text(),
                 'ownerlib.vive': (ADDITIVE / 'ownerlib.vive').read_text()}
        self.assertIn('pub resource Numbers using discard;', files['ownerlib.vive'])
        self.assertIn('pub domain Code =', files['ownerlib.vive'])
        self.assertIn('pub finish(take owner:Numbers', files['ownerlib.vive'])
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(files):
                pass
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIsNotNone(caught.exception.token.source)
        self.assertEqual(Path(caught.exception.token.source).name, 'ownerlib.vive')



if __name__ == '__main__':
    unittest.main()
