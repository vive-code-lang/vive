"""Independent public mixed named-outcome controls; author did not inspect compiler.

Frozen literal packet:09350546d. Fixture/API review is documented separately.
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
PACKET = ROOT / 'surface/tests/records/outcomes/mixed/public'


def fixture(row, cases, packet=PACKET):
    recipe = row
    if 'positive' in row:
        row = next(item for item in cases['accepted'] if item['id'] == row['positive'])
    files = {name: (packet / source).read_text() for name, source in row['files'].items()}
    if 'file' in recipe:
        files.update({name: (packet / source).read_text() for name, source in recipe.get('extra_files', {}).items()})
        for old, new in recipe.get('replace_once', []):
            if files[recipe['file']].count(old) != 1:
                raise ValueError('literal replacement must match once: ' + repr(old))
            files[recipe['file']] = files[recipe['file']].replace(old, new)
        files[recipe['file']] += recipe.get('append', '')
    return files


def scalar_api():
    value = {'profile': 'scalar-0', 'module': 'application',
             'domains': {'mixed_packets.Wide': [0, 255]},
             'functions': {'run': {'parameters': [['n', 'mixed_packets.Wide'], ['flag', 'Bool']],
                                   'result': 'mixed_packets.Wide'}}}
    wire = json.dumps(value, sort_keys=True, separators=(',', ':')).encode()
    return {**value, 'fingerprint': hashlib.sha256(wire).hexdigest()}


class PublicMixedRecordOutcomes(unittest.TestCase):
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

    def test_frozen_literal_recipes_replays_and_logical_schema_remain_independent(self):
        self.assertEqual(len(self.cases['accepted']), 1)
        self.assertEqual(len(self.cases['refused']), 8)
        self.assertEqual([row['expected']['value'] for row in self.cases['behaviors']],
                         [1, 10, 88, 89, 122, 126, 163, 165, 10, None])
        for row in [*self.cases['accepted'], *self.cases['refused']]:
            self.assertIn('mixed_packets.vive', fixture(row, self.cases))
        for row in self.cases['behaviors']:
            path, identity = row['reused_from'].split('#')
            old = json.loads((ROOT / path).read_text())['behaviors']
            prior = next(item for item in old if item['id'] == identity)
            self.assertEqual(row['inputs'], prior['inputs'])
            self.assertEqual(row['expected'], prior['expected'])
        self.assertEqual(self.cases['closed_records']['mixed_packets.Left'],
                         self.cases['closed_records']['mixed_packets.Right'])
        alternatives = dict(self.cases['closed_sums']['mixed_packets.Reply'])
        self.assertEqual(alternatives['Compared'], ['mixed_packets.Left', 'mixed_packets.Right'])
        self.assertEqual(alternatives['Trio'], ['mixed_packets.Left', 'mixed_packets.Mark', 'mixed_packets.Right'])
        self.assertTrue(all(len(fields) <= 3 for fields in alternatives.values()))

    def test_default_and_selected_source_apis_close_only_relevant_public_contracts(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files) as checked:
            self.assertEqual(checked.api('run'), scalar_api())
            self.assertNotIn('records', checked.api('run'))
            self.assertNotIn('sums', checked.api('run'))
        with self.checked(files, entry='mixed_packets.vive') as checked:
            selected = checked.api('copy')
            self.assertEqual(selected['functions']['copy'], {
                'parameters': [['value', 'mixed_packets.Reply']],
                'result': 'mixed_packets.Reply', 'surface_only': True})
            self.assertEqual(selected['sums'], self.cases['closed_sums'])
            self.assertEqual(selected['records'], self.cases['closed_records'])
            self.assertEqual(selected['domains'], self.cases['copy_domains'])
            inspect = checked.api('inspect')
            self.assertEqual(inspect['functions']['inspect'], {
                'parameters': [['value', 'mixed_packets.Reply']],
                'result': 'mixed_packets.Wide', 'surface_only': True})
            self.assertEqual(inspect['domains'], {**self.cases['copy_domains'], 'mixed_packets.Wide': [0, 255]})
            default = checked.api()
            self.assertEqual(default['sums'], self.cases['closed_sums'])
            self.assertEqual(default['records'], self.cases['closed_records'])
            self.assertEqual(set(default['functions']), {'make', 'copy', 'forward', 'inspect'})
            self.assertNotIn('hidden', default['functions'])
            self.assertIsInstance(json.dumps(default), str)

    def test_producers_admit_while_compound_inputs_refuse_native_entry(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='mixed_packets.vive') as checked:
            for name in self.cases['native_entry_refusals']['functions']:
                if name == 'make':
                    # #425 promotes this scalar-input producer; copy/forward/inspect take outcomes.
                    function = checked.api(name)['functions'][name]
                    self.assertNotIn('surface_only', function)
                    self.assertEqual(function['native_words']['result_words'], 6)
                    for emit in (lambda: Emitter(checked).program_export(name),
                                 lambda: emit_shared(checked, name)):
                        core, mapping = emit(); self.assertTrue(core); self.assertTrue(mapping)
                    continue
                self.assertIn(name, {'copy', 'forward', 'inspect'})
                self.assertTrue(checked.api(name)['functions'][name]['surface_only'])
                for strategy in ('inline', 'shared'):
                    with self.subTest(helper=name, strategy=strategy), self.assertRaises(Diagnostic) as caught:
                        if strategy == 'inline':
                            Emitter(checked).program_export(name)
                        else:
                            emit_shared(checked, name)
                    self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_both_lowerers_preserve_scalar_wrapper_and_logical_module_maps(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files) as checked:
            self.assertEqual(checked.api('run'), scalar_api())
            for strategy in ('inline', 'shared'):
                with self.subTest(strategy=strategy):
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

    def test_context_retains_distinct_nominals_and_ordered_logical_payload_closure(self):
        files = fixture(self.cases['accepted'][0], self.cases)
        with self.checked(files, entry='mixed_packets.vive') as checked:
            view = context.describe(checked, 'copy')
            self.assertEqual(view['functions']['copy']['parameters'], [['value', 'mixed_packets.Reply']])
            self.assertEqual(view['functions']['copy']['result'], 'mixed_packets.Reply')
            self.assertEqual(view['sums'], self.cases['closed_sums'])
            self.assertEqual(view['records'], self.cases['closed_records'])
            self.assertEqual(view['domains'], self.cases['copy_domains'])
            self.assertIsInstance(json.dumps(view), str)
        with self.checked(files) as checked:
            expanded = context.describe(checked, 'run', dependencies=True)
            self.assertEqual(expanded['sums'], self.cases['closed_sums'])
            self.assertEqual(expanded['records'], self.cases['closed_records'])
            self.assertEqual(expanded['domains'], {**self.cases['copy_domains'], 'mixed_packets.Wide': [0, 255]})
            self.assertNotIn('mixed_packets.hidden', expanded['functions'])
            self.assertIsInstance(json.dumps(expanded), str)

    def test_eight_frozen_refusals_and_direct_checked_unused_public_privacy(self):
        for row in self.cases['refused']:
            files = fixture(row, self.cases)
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
                with self.checked(files):
                    pass
            self.assertEqual(caught.exception.code, row['expected']['code'])
            if row['id'] in {'N01-private-record-export', 'N02-private-domain-export'}:
                with self.subTest(direct=row['id']), self.assertRaises(Diagnostic) as caught:
                    Checked(files['mixed_packets.vive'])
                self.assertEqual(caught.exception.code, 'S_VISIBILITY')

    def test_historical_public_exclusions_are_explicit_adoptions_not_rewritten_forecasts(self):
        for adoption in self.cases['adoptions']:
            packet = (ROOT / adoption['cases']).parent
            old = json.loads((ROOT / adoption['cases']).read_text())
            row = next(item for item in old['refused'] if item['id'] == adoption['id'])
            self.assertEqual(row['expected']['code'], 'S_UNSUPPORTED')
            with self.subTest(adoption=adoption['id']), self.checked(fixture(row, old, packet)) as checked:
                Emitter(checked).program_export('run')
                emit_shared(checked, 'run')
            # The importer's scalar API omits body-only library declarations.
            # Inspect the declaring module to review its public schema instead.
            entry = 'packets.vive' if 'packets.vive' in fixture(row, old, packet) else 'source.vive'
            with self.checked(fixture(row, old, packet), entry=entry) as declared:
                self.assertTrue(declared.api().get('sums'))
                for name, info in declared.api()['functions'].items():
                    if info.get('surface_only'):
                        with self.assertRaises(Diagnostic) as caught:
                            Emitter(declared).program_export(name)
                        self.assertEqual(caught.exception.code, 'S_ENTRY')


if __name__ == '__main__':
    unittest.main()
