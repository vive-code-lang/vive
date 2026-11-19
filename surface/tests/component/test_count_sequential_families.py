"""Independent #332 Source-only checks against c89b3687e's frozen packet.

Historical checks retain captured X3 metadata. The S-ITER-005 adoption uses
the actual current checked provider and Core inline/shared admission.
Three-family and #330 diagnostic-adoption controls are post-freeze additions.
"""
from contextlib import contextmanager
from copy import deepcopy
import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, export, load
from surface.tests.component import test_unchanged_scalar_match as current_provider
from surface.tests.structured_support import count_nodes, resource_finalizer


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/collections/counted/sequential'
ADDITIVE = PACKET / 'additive'
RECEIPT = ROOT / 'docs/research/results/surface-count-resource/prerequisites.json.gz'


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('literal replacement must match once: ' + repr(old))
    return text.replace(old, new)


def fixture(row, cases):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (PACKET / path).read_text() for name, path in row['files'].items()}
    if 'file' in recipe:
        name = recipe['file']
        for old, new in recipe.get('replace_once', []):
            files[name] = replace_once(files[name], old, new)
        files[name] += recipe.get('append', '')
    return files


def expected_run_api(*, three=False):
    value = {
        'profile': 'scalar-0', 'module': 'application',
        'domains': {'alpha.Count': [0, 17], 'beta.Count': [0, 17],
                    'alpha.Item': [0, 63], 'application.Total': [0, 3213 if three else 2142],
                    'application.Failure': [0, 8 if three else 5]},
        'functions': {'run': {
            'parameters': [['first', 'alpha.Count'], ['second', 'beta.Count'],
                           ['seed', 'alpha.Item'], ['capacity', 'alpha.Count'], ['guard', 'Bool']],
            'result': {'Result': ['application.Total', 'application.Failure']}}},
    }
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class CountSequentialFamilies(unittest.TestCase):
    provider = current_provider.UnchangedScalarMatch.provider
    core_admits = current_provider.UnchangedScalarMatch.core_admits

    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())
        receipt = json.loads(gzip.decompress(RECEIPT.read_bytes()))
        rows = [row for row in receipt['commands'] if row['label'] == 'X3-provider-snapshot']
        if len(rows) != 1:
            raise ValueError('one captured X3 snapshot required')
        cls.interface = json.loads(rows[0]['stdout'])['interface']

    @contextmanager
    def checked(self, files, entry='source.vive'):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name, text in files.items():
                (root / name).write_text(text)
            library = Provider.for_source(ROOT / 'core/std/owned_vector.vive', deepcopy(self.interface))
            yield load(root / entry, library), root

    def case(self, identity):
        return next(row for row in self.cases['accepted'] if row['id'] == identity)

    def assert_identities(self, checked, families=('alpha', 'beta')):
        self.assertEqual(set(checked.observation['resources']), {name + '.Numbers' for name in families})
        for name in families:
            self.assertEqual(resource_finalizer(checked, name + '.Numbers'), name + '.discard')
            self.assertEqual(checked.functions[name + '.fill']['access'], {'numbers': 'edit'})
            self.assertEqual(checked.functions[name + '.push']['parameters'][0][1], name + '.Numbers')
            self.assertEqual(checked.observation['providers'][name + '.push']['callee'], 'vector_push<word>')

    def assert_refused(self, identity):
        row = next(item for item in self.cases['refused'] if item['id'] == identity)
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(fixture(row, self.cases)):
                pass
        error = caught.exception
        expected = row['expected']
        self.assertEqual(error.code, expected['code'])
        if 'token' in expected:
            self.assertEqual(error.token.text, expected['token'])
        if 'message_contains' in expected:
            self.assertIn(expected['message_contains'], error.message)
        self.assertIsNotNone(error.token.source)
        self.assertEqual(Path(error.token.source).name, row['file'])

    def test_frozen_packet_recipes_and_history_values_remain_literal(self):
        self.assertEqual(len(self.cases['accepted']), 2)
        self.assertEqual(len(self.cases['refused']), 6)
        self.assertEqual(len(self.cases['histories']), 7)
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            self.assertEqual(set(files), {'alpha.vive', 'beta.vive', 'source.vive'})
            self.assertLess(files['source.vive'].index('closed := a.release(left);'),
                            files['source.vive'].index('match b.acquire('))
        for row in self.cases['refused']:
            self.assertIn(row['file'], fixture(row, self.cases))
        self.assertEqual([h['expected']['result'] for h in self.cases['histories']],
                         [['Ok', 0], ['Ok', 35], ['Err', 4], ['Err', 1], ['Err', 0], None, ['Err', 3]])
        # This method does not claim those runtime histories were executed.

    def test_ordinary_while_baseline_preserves_exact_scalar_api_and_nominals(self):
        files = fixture(self.case('P02-sequential-explicit-while-control'), self.cases)
        self.assertTrue(all('for ' not in text for text in files.values()))
        with self.checked(files) as (checked, _):
            self.assertEqual(checked.api(), expected_run_api())
            self.assertEqual(checked.api('run'), expected_run_api())
            self.assert_identities(checked)
            self.assertFalse(count_nodes(checked) and checked.observation['resources'])

    def test_sequential_count_preserves_nominals_and_adopts_nominal_diagnostic(self):
        files = fixture(self.case('P01-sequential-public-count-helpers'), self.cases)
        with self.checked(files) as (checked, _):
            self.assertEqual(checked.api(), expected_run_api())
            self.assertEqual(checked.api('run'), expected_run_api())
            self.assert_identities(checked)
            self.assertTrue(count_nodes(checked))
        # Explicit post-freeze adoption: #330 N05's former blanket singleton-
        # family S_RESOURCE refusal is superseded by its real nominal error.
        # Keep its historical CASES untouched and assert that old forecast exists.
        prior = ROOT / 'surface/tests/collections/counted/modules'
        cases = json.loads((prior / 'CASES.json').read_text())
        row = next(item for item in cases['refused'] if item['id'] == 'N05-two-canonical-families-count-profile')
        self.assertEqual(row['expected']['code'], 'S_RESOURCE')
        control = {'bag.vive': (prior / row['bag']).read_text(),
                   'source.vive': (prior / row['client']).read_text(),
                   row['extra']: (prior / row['extra']).read_text()}
        control[row['edit_file']] = replace_once(control[row['edit_file']], *row['replace_once']) + row['append']
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(control):
                pass
        self.assertEqual(caught.exception.code, 'S_TYPE')
        self.assertIn('other.Numbers', caught.exception.message)

    def test_both_emitters_preserve_executable_module_map_roles(self):
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.checked(files) as (checked, _):
                for strategy in ('inline', 'shared'):
                    with self.subTest(strategy=strategy):
                        text, mapping = export(checked, 'run', calls=strategy)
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
                        # Both resource modules have called executable fill
                        # bodies here, unlike #331's unused bag.fill body.
                        self.assertEqual(sources, {'source.vive', 'alpha.vive', 'beta.vive'})

    def test_owner_helper_apis_stay_source_only_for_each_canonical_family(self):
        files = fixture(self.case('P01-sequential-public-count-helpers'), self.cases)
        for name in ('alpha', 'beta'):
            with self.subTest(module=name), self.checked(files, entry=name + '.vive') as (checked, _):
                api = checked.api('fill')
                self.assertEqual(api['resources'], [name + '.Numbers'])
                self.assertEqual(api['functions']['fill'], {
                    'parameters': [['numbers', name + '.Numbers'], ['count', name + '.Count'],
                                   ['seed', name + '.Item'], ['guard', 'Bool']],
                    'result': {'Result': [name + '.Done', name + '.Refused']},
                    'surface_only': True, 'access': {'numbers': 'edit'}})
                self.assertNotIn('discard', checked.api()['functions'])
                for emit in (lambda: export(checked, 'fill'), lambda: export(checked, 'fill', calls='shared')):
                    with self.assertRaises(Diagnostic) as caught:
                        emit()
                    self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_wrong_nominal_while_neighbor_refuses_equal_core_layout(self):
        self.assert_refused('N01-while-wrong-nominal')

    def test_non_count_caller_adopts_second_owner_beside_count_helpers(self):
        # Preserve the literal old refusal. Only run has two live duties; its
        # imported fill helpers contain count and still receive their count cap.
        row = next(item for item in self.cases['refused']
                   if item['id'] == 'N02-second-acquisition-before-first-release')
        self.assertEqual(row['expected']['code'], 'S_RESOURCE')
        files = fixture(row, self.cases)
        self.assertNotIn('for ', files['source.vive'])
        self.assertIn('for i in 0..count', files['alpha.vive'])
        self.assertIn('for i in 0..count', files['beta.vive'])
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for name, text in files.items():
                (root/name).write_text(text)
            # Real current catalog, not the captured X3 projection. This Core
            # provider includes the unchanged vector operations and count fence.
            provider = self.provider(ROOT/'core/std/vector_transfer.vive', root)
            checked = load(root/'source.vive', provider)
            self.assertEqual(checked.api('run'), expected_run_api())
            self.assert_identities(checked)
            self.assertTrue(count_nodes(checked))
            for mode in ('inline', 'shared'):
                core, mapping = export(checked, 'run', calls=mode)
                self.assertTrue(mapping)
                path = root/('adopted-second-owner-'+mode+'.vive')
                path.write_text(core)
                self.core_admits(path)
            # Count-bearing functions retain the qualified one-owner cap;
            # non-count caller admission is not permission for two loop duties.
            fences = ROOT/'surface/tests/iteration/function-count-owner-limit/fences'
            directory = root/'count-fence'
            directory.mkdir()
            for name in ('bag.vive', 'count-one-owner-control.vive', 'count-two-owner-candidate.vive'):
                (directory/name).write_bytes((fences/name).read_bytes())
            load(directory/'count-one-owner-control.vive', provider)
            with self.assertRaises(Diagnostic) as caught:
                load(directory/'count-two-owner-candidate.vive', provider)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('at most 1 simultaneous Source owners are admitted', caught.exception.message)

    def test_consuming_continue_refuses_without_unreachable_tail(self):
        row = next(row for row in self.cases['refused'] if row['id'] == 'N03-consume-before-continue')
        self.assertNotIn('if guard', fixture(row, self.cases)['alpha.vive'])
        self.assert_refused(row['id'])

    def test_foreign_provider_binding_refuses(self):
        self.assert_refused('N04-foreign-provider-binding')

    def test_unused_invalid_second_module_body_is_checked(self):
        self.assert_refused('N05-unused-invalid-second-module-body')

    def test_first_owner_cannot_be_used_after_release(self):
        self.assert_refused('N06-use-after-first-release')

    def test_post_freeze_three_family_discriminator_has_no_arbitrary_two_limit(self):
        files = fixture(self.case('P01-sequential-public-count-helpers'), self.cases)
        files['source.vive'] = (ADDITIVE / 'source-three.vive').read_text()
        files['gamma.vive'] = (ADDITIVE / 'gamma.vive').read_text()
        with self.checked(files) as (checked, _):
            self.assert_identities(checked, ('alpha', 'beta', 'gamma'))
            self.assertEqual(checked.api(), expected_run_api(three=True))
            self.assertTrue(count_nodes(checked))
            for emit in (lambda: export(checked, 'run'), lambda: export(checked, 'run', calls='shared')):
                text, mapping = emit()
                self.assertIn('call vector_push<word> ', text)
                self.assertEqual({row['source'] for row in mapping if row.get('source')},
                                 {'source.vive', 'alpha.vive', 'beta.vive', 'gamma.vive'})


    def test_post_freeze_two_families_in_one_module_keep_distinct_finalizers(self):
        files = {'pair.vive': (ADDITIVE / 'pair.vive').read_text(),
                 'source.vive': (ADDITIVE / 'source-pair.vive').read_text()}
        with self.checked(files) as (checked, _):
            self.assertEqual(set(checked.observation['resources']), {'pair.Left', 'pair.Right'})
            self.assertTrue(count_nodes(checked))
            for name in ('left', 'right'):
                nominal = 'pair.' + name.capitalize()
                self.assertEqual(resource_finalizer(checked, nominal), 'pair.discard_' + name)
                self.assertEqual(checked.functions['pair.fill_' + name]['access'], {'owner': 'edit'})
                self.assertEqual(checked.functions['pair.push_' + name]['parameters'][0][1], nominal)
                self.assertEqual(checked.observation['providers']['pair.push_' + name]['callee'], 'vector_push<word>')
            api = checked.api('run')
            self.assertEqual(api['functions']['run'], {
                'parameters': [['count', 'pair.Count'], ['seed', 'pair.Item']],
                'result': 'pair.Total'})
            self.assertNotIn('resources', api)
        broken = dict(files)
        broken['pair.vive'] = replace_once(broken['pair.vive'],
            'pub resource Right using discard_right;', 'pub resource Right using discard_left;')
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(broken):
                pass
        self.assertEqual(caught.exception.code, 'S_RESOURCE')



if __name__ == '__main__':
    unittest.main()
