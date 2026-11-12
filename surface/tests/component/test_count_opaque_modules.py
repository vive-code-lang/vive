"""Independent #330 Source checks; no Core/query/Reference/native execution.

The Source and refusal oracles were frozen at e82c65b before implementation.
X3 is retained real declaration metadata, not a query or runtime approval.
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
PACKET = ROOT / 'surface/tests/collections/counted/modules'
RECEIPT = ROOT / 'docs/research/results/surface-count-resource/prerequisites.json.gz'

# These locations identify authored faults in the frozen literal Sources. They
# do not obtain tokens or offsets from the compiler under test.
ANCHORS = {
    'N01-take-before-continuing-edge': ('bag.vive', 'closed := release(numbers); continue;', 'continue'),
    'N02-immutable-count-index': ('bag.vive', '        i = 0;', 'i'),
    'N03-transitive-hidden-acquisition': ('bag.vive', 'made := construct(0);', 'construct'),
    'N04-foreign-private-operation-forgery': ('source.vive', 'forge(edit numbers:', 'forge'),
    'N05-two-canonical-families-count-profile': ('bag.vive', 'for i in 0..count {', 'for'),
    'N06-unused-body-unbound-name': ('bag.vive', 'return missing_code;', 'missing_code'),
    'N07-no-count-nominal-mismatch': ('source.vive', 'other.push(owner,other.Item(value))', 'owner'),
}


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError('frozen replacement must match exactly once: ' + repr(old))
    return text.replace(old, new)


def fixture(row, cases):
    """Only the frozen file choices and literal replacement/append recipes."""
    files = {'bag.vive': (PACKET / row['bag']).read_text(),
             'source.vive': (PACKET / row.get('client', 'source.vive')).read_text()}
    recipe = row
    if 'same_client_edits_as' in row:
        recipe = next(item for item in cases['refused']
                      if item['id'] == row['same_client_edits_as'])
    extra = row.get('extra', recipe.get('extra'))
    if extra:
        files[extra] = (PACKET / extra).read_text()
    if 'edit_file' in recipe:
        name = recipe['edit_file']
        if 'replace_once' in recipe:
            files[name] = replace_once(files[name], *recipe['replace_once'])
        files[name] += recipe.get('append', '')
    return files


def location(files, case_id):
    name, fragment, token = ANCHORS[case_id]
    text = files[name]
    if text.count(fragment) != 1 or fragment.count(token) != 1:
        raise ValueError('ambiguous frozen fault anchor: ' + case_id)
    offset = text.index(fragment) + fragment.index(token)
    return name, text.count('\n', 0, offset) + 1, offset - text.rfind('\n', 0, offset)


def expected_run_api():
    """Full literal public contract, independently selected from the packet."""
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


class CountOpaqueModules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())
        receipt = json.loads(gzip.decompress(RECEIPT.read_bytes()))
        rows = [row for row in receipt['commands'] if row['label'] == 'X3-provider-snapshot']
        if len(rows) != 1:
            raise ValueError('one captured X3 snapshot is required')
        cls.interface = json.loads(rows[0]['stdout'])['interface']

    def setUp(self):
        # These tests must fail rather than launch a provider/compiler target.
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

    def assert_diagnostic(self, files, expected, name, line, column, *, entry='source.vive'):
        with self.assertRaises(Diagnostic) as caught:
            with self.checked(files, entry=entry):
                pass
        error = caught.exception
        self.assertEqual(error.code, expected['code'])
        self.assertEqual(error.token.text, expected['token'])
        self.assertEqual((error.token.line, error.token.column), (line, column))
        self.assertIsNotNone(error.token.source)
        self.assertEqual(Path(error.token.source).name, name)
        if 'message' in expected:
            self.assertEqual(error.message, expected['message'])
        if 'message_contains' in expected:
            self.assertIn(expected['message_contains'], error.message)

    def assert_refusal(self, row):
        files = fixture(row, self.cases)
        name, line, column = location(files, row['id'])
        self.assert_diagnostic(files, row['expected'], name, line, column)

    def test_frozen_recipes_assemble_without_ambiguous_replacements(self):
        self.assertEqual(len(self.cases['accepted']), 4)
        self.assertEqual(len(self.cases['refused']), 6)
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            self.assertEqual(files['bag.vive'], (PACKET / row['bag']).read_text())
            self.assertEqual(files['source.vive'], (PACKET / row['client']).read_text())
        for row in [*self.cases['refused'], self.cases['ordinary_neighbor']]:
            with self.subTest(case=row['id']):
                files = fixture(row, self.cases)
                name, line, column = location(files, row['id'])
                token = row['expected']['token']
                self.assertEqual(files[name].splitlines()[line - 1][column - 1:column - 1 + len(token)], token)
        captured = self.cases['runtime'][-1]['explicit_control']
        text = replace_once((PACKET / captured['bag']).read_text(), *captured['replace_once'])
        self.assertIn('bound:Count := count;', text)
        self.assertIn('while i < bound {\n        count = 0;', text)

    def test_explicit_while_neighbor_admits_with_exact_public_api(self):
        row = self.cases['accepted'][1]
        with self.checked(fixture(row, self.cases)) as (checked, _):
            self.assertEqual(checked.api(), expected_run_api())
            self.assertEqual(checked.api('run'), expected_run_api())
            self.assertFalse(checked.count_resource_profile)

    def test_four_frozen_positives_preserve_exact_api_and_nominal_owner(self):
        for row in self.cases['accepted']:
            with self.subTest(case=row['id']), self.checked(fixture(row, self.cases)) as (checked, _):
                self.assertEqual(checked.api(), expected_run_api())
                self.assertEqual(checked.api('run'), expected_run_api())
                self.assertEqual(set(checked.resources), {'bag.Numbers'})
                self.assertEqual(checked.resources['bag.Numbers'].text, 'bag.discard')
                self.assertEqual(checked.functions['bag.fill'].modes, {'numbers': 'edit'})
                self.assertEqual(bool(checked.count_resource_profile), row['bag'] != 'bag-while.vive')

    def test_inline_and_shared_emission_keep_owner_calls_and_source_maps(self):
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.checked(files) as (checked, root):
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
                                # Module maps use logical paths relative to the graph root.
                                self.assertFalse(source.is_absolute())
                                self.assertEqual(source.parent, Path('.'))
                                self.assertIn(source.as_posix(), files)
                                sources.add(source.as_posix())
                        self.assertEqual(sources, {'bag.vive', 'source.vive'})

    def test_counted_public_edit_helper_stays_source_only(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='bag.vive') as (checked, _):
            api = checked.api('fill')
            self.assertEqual(api['resources'], ['bag.Numbers'])
            self.assertEqual(api['functions']['fill'], {
                'parameters': [['numbers', 'bag.Numbers'], ['count', 'bag.Count'],
                               ['seed', 'bag.Item'], ['guard', 'Bool']],
                'result': {'Result': ['bag.Done', 'bag.Refused']},
                'surface_only': True, 'access': {'numbers': 'edit'}})
            self.assertNotIn('discard', checked.api()['functions'])
            for emit in (lambda: Emitter(checked).program_export('fill'), lambda: emit_shared(checked, 'fill')):
                with self.assertRaises(Diagnostic) as caught:
                    emit()
                self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_six_frozen_refusals_with_reviewed_diagnostic_precedence(self):
        # Original forecasts remain in CASES.json and the saved first harness.
        # N01/N03 contain independent earlier failures; do not reorder compiler
        # validation merely to force a deeper intended diagnostic.
        reviewed = {
            'N01-take-before-continuing-edge':
                ({'code': 'S_UNSUPPORTED', 'token': 'if'}, 'bag.vive', 22, 9),
            'N03-transitive-hidden-acquisition':
                ({'code': 'S_RESOURCE', 'token': 'b.fill'}, 'source.vive', 13, 19),
            # #332 admits sequential families; preserve the old profile forecast
            # in CASES and use the existing N07 nominal-neighbor obligation.
            'N05-two-canonical-families-count-profile':
                ({'code': 'S_TYPE', 'token': 'owner', 'message_contains': 'other.Numbers'}, 'source.vive', 44, 23),
        }
        for row in self.cases['refused']:
            with self.subTest(case=row['id']):
                if row['id'] in reviewed:
                    expected, name, line, column = reviewed[row['id']]
                    self.assert_diagnostic(fixture(row, self.cases), expected, name, line, column)
                else:
                    self.assert_refusal(row)

    def test_additive_consuming_continue_without_unreachable_statement(self):
        row = next(row for row in self.cases['refused'] if row['id'] == 'N01-take-before-continuing-edge')
        files = fixture(row, self.cases)
        files['bag.vive'] = replace_once(files['bag.vive'],
            '        if guard { checked := Tiny(i); }\n', '')
        name, line, column = location(files, row['id'])
        self.assert_diagnostic(files, row['expected'], name, line, column)

    def test_additive_acquiring_loop_in_defining_module_entry(self):
        row = next(row for row in self.cases['refused'] if row['id'] == 'N03-transitive-hidden-acquisition')
        files = fixture(row, self.cases)
        name, line, column = location(files, row['id'])
        self.assert_diagnostic(files, row['expected'], name, line, column, entry='bag.vive')

    def test_no_count_neighbor_keeps_ordinary_nominal_type_refusal(self):
        self.assert_refusal(self.cases['ordinary_neighbor'])

    def test_endpoint_write_control_admits_without_a_count_profile(self):
        control = self.cases['runtime'][-1]['explicit_control']
        files = {'bag.vive': replace_once((PACKET / control['bag']).read_text(), *control['replace_once']),
                 'source.vive': (PACKET / 'source.vive').read_text()}
        with self.checked(files) as (checked, _):
            self.assertFalse(checked.count_resource_profile)
            self.assertEqual(checked.api(), expected_run_api())


if __name__ == '__main__':
    unittest.main()
