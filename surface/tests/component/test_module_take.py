"""Independent public Source-only take-body module expectations; execution unrun.

Historical captured X3 metadata only. Private ROOT parents[4], PACKET sibling.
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
PACKET = ROOT / 'surface/tests/resources/module-take'
PRIOR = ROOT / 'surface/tests/resources/take-helpers'
RECEIPT = ROOT / 'docs/research/results/surface-count-resource/prerequisites.json.gz'


def fixture(row, cases):
    recipe = row
    if 'positive' in row:
        row = next(r for r in cases['accepted'] if r['id'] == row['positive'])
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
    payload = ['ownerlib.Item', 'ownerlib.Done', 'ownerlib.Done']
    value = {
        'profile': 'scalar-0', 'module': 'application',
        'domains': {'ownerlib.Count': [0, 17], 'ownerlib.Item': [0, 63], 'ownerlib.Done': [0, 0]},
        'functions': {'run': {
            'parameters': [['count', 'ownerlib.Count'], ['seed', 'ownerlib.Item'],
                           ['capacity', 'ownerlib.Count'], ['guard', 'Bool']],
            'result': 'application.Report'}},
        'sums': {'application.Report': [['Complete', payload], ['OpenRefused', []],
                                      ['Refused', payload], ['ReleaseRefused', payload]]},
    }
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class ModuleTake(unittest.TestCase):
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
    def checked(self, files, entry='source.vive'):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            library = CoreLibrary.for_source(ROOT / 'core/std/owned_vector.vive', deepcopy(self.interface))
            yield load(root / entry, library), root

    def test_literal_recipes_and_three_explicitly_reused_histories(self):
        self.assertEqual(len(self.cases['accepted']), 2)
        self.assertEqual(len(self.cases['refused']), 2)
        self.assertEqual(len(self.cases['runtime']), 3)
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertEqual(set(fixture(row, self.cases)), {'ownerlib.vive', 'source.vive'})
        prior = json.loads((PRIOR / 'CASES.json').read_text())['runtime']
        for row in self.cases['runtime']:
            old = next(r for r in prior if r['id'] == row['id'])
            for key in ('inputs', 'deny_allocation', 'reference', 'native', 'physical_outputs'):
                self.assertEqual(row.get(key), old.get(key))
            self.assertTrue(row['reused_from'].endswith('#' + row['id']))
        self.assertEqual([row['native']['words'] for row in self.cases['runtime']],
                         [[0, 7, 0, 0], [2, 0, 0, 0], []])

    def test_public_source_consuming_helper_preserves_exact_scalar_client_api(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as (checked, _):
                self.assertEqual(checked.api(), expected_run_api())
                self.assertEqual(checked.api('run'), expected_run_api())
                self.assertEqual(set(checked.resources), {'ownerlib.Numbers'})
                self.assertEqual(checked.resources['ownerlib.Numbers'].text, 'ownerlib.discard')
                self.assertEqual(checked.functions['ownerlib.finish'].modes, {'owner': 'take'})
                self.assertFalse(checked.count_resource_profile)

    def test_public_take_helper_is_source_only_and_cannot_export_native_owner(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='ownerlib.vive') as (checked, _):
            api = checked.api('finish')
            self.assertEqual(api['resources'], ['ownerlib.Numbers'])
            self.assertEqual(api['functions']['finish'], {
                'parameters': [['owner', 'ownerlib.Numbers'], ['seed', 'ownerlib.Item'], ['guard', 'Bool']],
                'result': {'Result': ['ownerlib.Item', 'ownerlib.Code']},
                'surface_only': True, 'access': {'owner': 'take'}})
            self.assertNotIn('discard', checked.api()['functions'])
            for emit in (lambda: Emitter(checked).program_export('finish'), lambda: emit_shared(checked, 'finish')):
                with self.assertRaises(Diagnostic) as caught:
                    emit()
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_both_emitters_preserve_called_helper_module_source_maps(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as (checked, _):
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        core, mapping = (Emitter(checked).program_export('run') if strategy == 'inline'
                                         else emit_shared(checked, 'run'))
                        for operation in ('vector_init', 'vector_push', 'vector_pop', 'vector_drop'):
                            self.assertIn('call ' + operation + '<word> ', core)
                        self.assertTrue(mapping)
                        sources = set()
                        for position in mapping:
                            self.assertIs(type(position['core_line']), int)
                            self.assertGreaterEqual(position['core_line'], 1)
                            self.assertLessEqual(position['core_line'], len(core.splitlines()))
                            self.assertGreaterEqual(position['line'], 1)
                            self.assertGreaterEqual(position['column'], 1)
                            if position.get('source'):
                                self.assertIn(position['source'], {'source.vive', 'ownerlib.vive'})
                                sources.add(position['source'])
                        self.assertEqual(sources, {'source.vive', 'ownerlib.vive'})

    def test_private_signature_and_foreign_provider_binding_remain_refused(self):
        for row in self.cases['refused']:
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(fixture(row, self.cases)):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            if 'message_contains' in row['expected']:
                self.assertIn(row['expected']['message_contains'], caught.exception.message)
            self.assertIsNotNone(caught.exception.token.source)
            self.assertEqual(Path(caught.exception.token.source).name, row['file'])

    def test_prior_private_only_refusal_is_explicitly_adopted_without_rewriting_case(self):
        prior = json.loads((PRIOR / 'additive/CASES.json').read_text())['public_body_negative']
        self.assertEqual(prior['expected']['code'], 'S_RESOURCE')
        files = {'source.vive': (PRIOR / 'additive' / prior['source']).read_text(),
                 **{name: (PRIOR / 'additive' / name).read_text() for name in prior['files']}}
        with self.checked(files) as (checked, _):
            self.assertEqual(checked.functions['ownerlib.finish'].modes, {'owner': 'take'})
            self.assertNotIn('resources', checked.api('run'))
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')


if __name__ == '__main__':
    unittest.main()
