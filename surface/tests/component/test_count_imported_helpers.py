"""Independent importing-helper packet; authored before implementation testing.

Only captured historical X3 declaration metadata is used. No provider query,
Core build, reference execution or native execution belongs in these tests.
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
PACKET = ROOT / 'surface/tests/collections/counted/imported'
RECEIPT = ROOT / 'docs/research/results/surface-count-resource/prerequisites.json.gz'


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('literal replacement must match once: ' + repr(old))
    return text.replace(old, new)


def fixture(row, cases):
    recipe = row
    if 'accepted' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['accepted'])
    files = {'bag.vive': (PACKET / 'bag.vive').read_text(),
             'source.vive': (PACKET / row['client']).read_text()}
    if 'policy' in row:
        files['policy.vive'] = (PACKET / row['policy']).read_text()
    if 'extra' in recipe:
        files[recipe['extra']] = (PACKET / recipe['extra']).read_text()
    if 'file' in recipe:
        name = recipe['file']
        for old, new in recipe.get('replace', []):
            files[name] = replace_once(files[name], old, new)
        files[name] += recipe.get('append', '')
    return files


def expected_run_api():
    payload = ['bag.Total', 'bag.Item', 'bag.Count']
    value = {
        'profile': 'scalar-0', 'module': 'application',
        'domains': {'bag.Count': [0, 17], 'bag.Item': [0, 63], 'bag.Total': [0, 1071]},
        'functions': {'run': {
            'parameters': [['count', 'bag.Count'], ['seed', 'bag.Item'],
                           ['capacity', 'bag.Count'], ['guard', 'Bool']],
            'result': 'application.Report'}},
        'sums': {'application.Report': [['Complete', payload], ['OpenRefused', []],
                                      ['PushRefused', payload], ['ReleaseRefused', payload]]},
    }
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class CountImportedHelpers(unittest.TestCase):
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

    def case(self, identity):
        return next(row for row in self.cases['accepted'] if row['id'] == identity)

    def assert_public_run(self, checked):
        self.assertEqual(checked.api(), expected_run_api())
        self.assertEqual(checked.api('run'), expected_run_api())
        self.assertEqual(set(checked.resources), {'bag.Numbers'})
        self.assertEqual(checked.resources['bag.Numbers'].text, 'bag.discard')

    def assert_refused(self, identity):
        row = next(item for item in self.cases['refused'] if item['id'] == identity)
        files = fixture(row, self.cases)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(files):
                pass
        error = caught.exception
        self.assertEqual(error.code, row['expected']['code'])
        # Visibility failures can originate at the linker's name component;
        # freeze their code/message rather than invent a token representation.
        if identity not in {'N03-private-discard-access', 'N04-foreign-operation-binding'}:
            self.assertEqual(error.token.text, row['token'])
        self.assertIsNotNone(error.token.source)
        self.assertEqual(Path(error.token.source).name, row['file'])
        expected = row['expected']
        if 'message' in expected:
            self.assertEqual(error.message, expected['message'])
        if 'message_contains' in expected:
            self.assertIn(expected['message_contains'], error.message)

    def test_packet_integrity_and_six_explicitly_reused_histories(self):
        canonical = ROOT / 'surface/tests/collections/counted/modules/bag-while.vive'
        self.assertEqual((PACKET / 'bag.vive').read_bytes(), canonical.read_bytes())
        self.assertEqual(len(self.cases['accepted']), 6)
        self.assertEqual(len(self.cases['refused']), 6)
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            self.assertNotIn('for ', files['bag.vive'])
            self.assertEqual('policy.vive' in files, 'policy' in row)
        for row in self.cases['refused']:
            files = fixture(row, self.cases)
            self.assertEqual(files[row['file']].count(row['anchor']), 1)
            self.assertEqual(row['anchor'].count(row['token']), 1)
        original = json.loads((ROOT / 'surface/tests/collections/counted/modules/CASES.json').read_text())['runtime']
        self.assertEqual(len(self.cases['runtime']), 6)
        for retained, reused in zip(original, self.cases['runtime']):
            self.assertEqual(retained['id'], reused['id'])
            for key in ('inputs', 'deny_allocation', 'semantic', 'reference', 'native'):
                self.assertEqual(retained[key], reused[key])
            self.assertEqual(retained.get('physical_outputs'), reused.get('physical_outputs'))
            self.assertTrue(reused['reused_history_from'].endswith('#' + retained['id']))

    def test_private_root_count_and_while_preserve_scalar_api(self):
        for identity in ('P01-private-root-count', 'P02-private-root-while'):
            with self.subTest(case=identity), self.checked(fixture(self.case(identity), self.cases)) as (checked, _):
                self.assert_public_run(checked)
                self.assertEqual(checked.functions['fill'].modes, {'numbers': 'edit'})
                self.assertNotIn('fill', checked.api()['functions'])
                self.assertEqual(bool(checked.count_resource_profile), identity == 'P01-private-root-count')

    def test_policy_count_while_and_captured_endpoint_preserve_scalar_api(self):
        for identity in ('P03-public-policy-count', 'P04-public-policy-while', 'P05-policy-captured-endpoint'):
            with self.subTest(case=identity), self.checked(fixture(self.case(identity), self.cases)) as (checked, _):
                self.assert_public_run(checked)
                self.assertEqual(checked.functions['policy.fill'].modes, {'numbers': 'edit'})
                self.assertEqual(bool(checked.count_resource_profile), identity != 'P04-public-policy-while')
                self.assertEqual(set(checked.module_sources), {'bag.vive', 'policy.vive', 'source.vive'})

    def test_two_import_aliases_keep_one_canonical_family(self):
        files = fixture(self.case('P06-two-aliases-one-family'), self.cases)
        with self.checked(files) as (checked, _):
            self.assert_public_run(checked)
            self.assertTrue(checked.count_resource_profile)
        with self.checked(files, entry='policy.vive') as (checked, _):
            self.assertEqual(checked.api('fill')['functions']['fill']['parameters'][0],
                             ['numbers', 'bag.Numbers'])

    def test_public_policy_helper_is_surface_only_and_not_native_exportable(self):
        files = fixture(self.case('P03-public-policy-count'), self.cases)
        with self.checked(files, entry='policy.vive') as (checked, _):
            api = checked.api('fill')
            self.assertEqual(api['resources'], ['bag.Numbers'])
            self.assertEqual(api['functions']['fill'], {
                'parameters': [['numbers', 'bag.Numbers'], ['count', 'bag.Count'],
                               ['seed', 'bag.Item'], ['guard', 'Bool']],
                'result': {'Result': ['bag.Done', 'bag.Refused']},
                'surface_only': True, 'access': {'numbers': 'edit'}})
            self.assertNotIn('Tiny', api['domains'])
            for emit in (lambda: Emitter(checked).program_export('fill'), lambda: emit_shared(checked, 'fill')):
                with self.assertRaises(Diagnostic) as caught:
                    emit()
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_inline_shared_emission_preserves_public_operations_and_module_maps(self):
        for identity in ('P01-private-root-count', 'P03-public-policy-count', 'P05-policy-captured-endpoint'):
            files = fixture(self.case(identity), self.cases)
            with self.subTest(case=identity), self.checked(files) as (checked, _):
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
                            if position.get('source'):
                                source = Path(position['source'])
                                self.assertFalse(source.is_absolute())
                                self.assertEqual(source.parent, Path('.'))
                                self.assertIn(source.as_posix(), files)
                                sources.add(source.as_posix())
                        # Imported declarations emit at their caller; bag.fill is
                        # unused. Only root/policy executable bodies are mapped.
                        expected_sources = {'source.vive'}
                        if 'policy.vive' in files:
                            expected_sources.add('policy.vive')
                        self.assertEqual(sources, expected_sources)

    def test_consuming_continue_refuses_without_unreachable_tail(self):
        row = next(row for row in self.cases['refused'] if row['id'] == 'N01-consuming-continue')
        self.assertNotIn('if guard', fixture(row, self.cases)['policy.vive'])
        self.assert_refused(row['id'])

    def test_count_index_is_immutable(self):
        self.assert_refused('N02-count-index-write')

    def test_policy_cannot_call_private_resource_discard(self):
        self.assert_refused('N03-private-discard-access')

    def test_policy_cannot_bind_foreign_resource_operation(self):
        self.assert_refused('N04-foreign-operation-binding')

    def test_unused_invalid_imported_body_is_checked(self):
        self.assert_refused('N05-unused-invalid-imported-body')

    def test_no_count_neighbor_preserves_nominal_owner_mismatch(self):
        row = next(row for row in self.cases['refused'] if row['id'] == 'N06-while-nominal-neighbor')
        self.assertTrue(all('for ' not in text for text in fixture(row, self.cases).values()))
        self.assert_refused(row['id'])


if __name__ == '__main__':
    unittest.main()
