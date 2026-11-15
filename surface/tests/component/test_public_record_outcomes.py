"""Independent public Source-only record-outcome contracts; author execution unrun.

Private ROOT parents[3], PACKET/INFORMED sibling folders; repoint on integration.
"""
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tools import context

ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / 'surface/tests/records/outcomes/public'
INFORMED = PACKET / 'informed'


def fixture(row, cases):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (PACKET / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        files.update({name: (PACKET / source).read_text() for name, source in recipe.get('extra_files', {}).items()})
        for old, new in recipe.get('replace_once', []):
            if files[recipe['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[recipe['file']] = files[recipe['file']].replace(old, new)
        files[recipe['file']] += recipe.get('append', '')
    return files


def scalar_api():
    value = {'profile': 'scalar-0', 'module': 'application',
             'domains': {'packets.Wide': [0, 63]},
             'functions': {'run': {'parameters': [['n', 'packets.Wide'], ['flag', 'Bool']],
                                   'result': 'packets.Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class PublicRecordOutcomes(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((PACKET / 'CASES.json').read_text())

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
            yield load(root / entry)

    def test_literal_recipes_and_reused_status_rows_are_preserved(self):
        self.assertEqual(len(self.cases['accepted']), 2)
        self.assertEqual(len(self.cases['refused']), 8)
        self.assertEqual(len(self.cases['behaviors']), 12)
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('packets.vive', fixture(row, self.cases))
        for row in self.cases['behaviors']:
            path, identity = row['reused_from'].split('#')
            original = json.loads((ROOT / path).read_text())['behaviors']
            old = next(item for item in original if item['id'] == identity)
            self.assertEqual(row['inputs'], old['inputs'])
            self.assertEqual(row['expected'], old['expected'])
        informed = json.loads((INFORMED / 'CASES.json').read_text())
        self.assertEqual([row['expected']['value'] for row in informed['behaviors']],
                         [[0, 8], [1, 0], [1, 0], None])
        self.assertEqual(informed['behaviors'][-1]['expected']['physical_output'], [987654321, 987654321])

    def test_public_apis_close_contracts_and_distinguish_native_producers(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files) as checked:
            self.assertEqual(checked.api('run'), scalar_api())
            self.assertNotIn('records', checked.api('run'))
            self.assertNotIn('sums', checked.api('run'))
        with self.checked(files, entry='packets.vive') as checked:
            result = checked.api('copy_result')
            compound = {'Result': ['packets.Pair', 'packets.Code']}
            self.assertEqual(result['functions']['copy_result'], {
                'parameters': [['value', compound]], 'result': compound, 'surface_only': True})
            self.assertEqual(result['records'], self.cases['closed_records'])
            self.assertEqual(result['domains'], {'packets.Count': [0, 17], 'packets.Code': [0, 0]})
            self.assertNotIn('packets.Reply', result.get('sums', {}))
            named = checked.api('copy_reply')
            self.assertEqual(named['functions']['copy_reply'], {
                'parameters': [['value', 'packets.Reply']], 'result': 'packets.Reply', 'surface_only': True})
            self.assertEqual(named['records'], self.cases['closed_records'])
            self.assertEqual(named['sums'], self.cases['closed_sums'])
            self.assertEqual(named['domains'], {'packets.Count': [0, 17], 'packets.Code': [0, 0]})
            default = checked.api()
            self.assertIn('packets.Reply', default['sums'])
            self.assertNotIn('hidden_result', default['functions'])
            for name in self.cases['native_entry_refusals']['functions']:
                # #425 promotes only scalar-input producers, not these compound inputs.
                if name in {'copy_result', 'copy_reply'}:
                    self.assertTrue(default['functions'][name]['surface_only'])
                else:
                    self.assertIn(name, {'make_result', 'forward_result', 'make_reply', 'forward_reply'})
                    function = default['functions'][name]
                    self.assertNotIn('surface_only', function)
                    self.assertEqual(function['native_words']['result_words'],
                                     3 if name.endswith('result') else 4)
            self.assertIsInstance(json.dumps(default), str)

    def test_producers_admit_while_compound_inputs_refuse_native_entry(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='packets.vive') as checked:
            for name in self.cases['native_entry_refusals']['functions']:
                for strategy in ('inline', 'shared'):
                    if name in {'make_result', 'forward_result', 'make_reply', 'forward_reply'}:
                        # Original S_ENTRY receipt remains frozen; #425 adds this producer grant.
                        core, mapping = (Emitter(checked).program_export(name) if strategy == 'inline'
                                         else emit_shared(checked, name))
                        self.assertTrue(core); self.assertTrue(mapping)
                        continue
                    self.assertIn(name, {'copy_result', 'copy_reply'})
                    with self.subTest(helper=name, strategy=strategy), self.assertRaises(Diagnostic) as caught:
                        if strategy == 'inline':
                            Emitter(checked).program_export(name)
                        else:
                            emit_shared(checked, name)
                    self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_imported_construction_matching_question_and_context_remain_source_only(self):
        for row in self.cases['accepted']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.checked(files) as checked:
                self.assertEqual(checked.api('run'), scalar_api())
                view = context.describe(checked, 'run', dependencies=True)
                self.assertEqual(view['records'], self.cases['closed_records'])
                self.assertEqual(view['domains'], {
                    'packets.Wide': [0, 63], 'packets.Count': [0, 17], 'packets.Code': [0, 0]})
                if row['id'] == 'P02-public-named-source-contract':
                    self.assertEqual(view['sums'], self.cases['closed_sums'])
                self.assertIsInstance(json.dumps(view), str)
                for strategy in ('inline', 'shared'):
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
                            self.assertIn(position['source'], files)
                            sources.add(position['source'])
                    self.assertEqual(sources, set(files))

    def test_privacy_nominal_errors_and_core_profile_exclusions_are_preserved(self):
        for row in self.cases['refused']:
            files = fixture(row, self.cases)
            if row['id'] == 'N07-mixed-record-arm':
                # S-OUTCOME-011 adopts the closed public mixed declaration.
                self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
                with self.checked(files, entry='packets.vive') as declared:
                    self.assertTrue(any(name.endswith('Bad') for name in declared.api()['sums']))
                continue
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(files):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            if row['id'] in {'N01-private-record-payload', 'N02-private-error-domain'}:
                # The public library has no imports: direct Checked must enforce
                # the same closed visibility even for unused declarations.
                with self.subTest(direct=row['id']), self.assertRaises(Diagnostic) as caught:
                    Checked(files['packets.vive'])
                self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_old_public_exclusions_are_explicitly_adopted_without_rewriting_cases(self):
        prior = ROOT / 'surface/tests/records/outcomes'
        old = json.loads((prior / 'CASES.json').read_text())
        for identity in self.cases['adoptions']['ids']:
            row = next(item for item in old['refused'] if item['id'] == identity)
            self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
            source = (prior / old['accepted'][0]['files']['source.vive']).read_text() if row['positive'] == 'P01-result-explicit' else (prior / 'named.vive').read_text()
            for before, after in row.get('replace_once', []):
                self.assertEqual(source.count(before), 1)
                source = source.replace(before, after)
            source += row.get('append', '')
            with self.subTest(adoption=identity), self.checked({'source.vive': source}) as checked:
                Emitter(checked).program_export('run')
                emit_shared(checked, 'run')
                if identity == 'N03-public-record-outcome-helper':
                    function = checked.api('make')['functions']['make']
                    self.assertNotIn('surface_only', function)  # #425 producer-only adoption.
                    self.assertEqual(function['native_words']['result_words'], 3)
                    Emitter(checked).program_export('make')
                    emit_shared(checked, 'make')
                else:
                    self.assertTrue(any(name.endswith('Reply') for name in checked.api()['sums']))

    def test_informed_new_scalar_result_composition_retains_legacy_two_word_contract(self):
        # This is NEW admission of records plus public scalar Result; the host
        # result stays legacy [tag,payload], not a native record-outcome carrier.
        files = {'source.vive': (INFORMED / 'scalar-result.vive').read_text(),
                 'packets.vive': (PACKET / 'packets.vive').read_text()}
        with self.checked(files) as checked:
            api = checked.api('run')
            self.assertEqual(api['functions']['run'], {
                'parameters': [['n', 'packets.Wide'], ['flag', 'Bool']],
                'result': {'Result': ['packets.Wide', 'packets.Code']}})
            self.assertFalse(api['functions']['run'].get('surface_only', False))
            self.assertEqual(api['domains'], {'packets.Wide': [0, 63], 'packets.Code': [0, 0]})
            self.assertNotIn('records', api)
            self.assertNotIn('sums', api)
            Emitter(checked).program_export('run')
            emit_shared(checked, 'run')


if __name__ == '__main__':
    unittest.main()
