"""Separate pattern helpers keep normal scope, custody and expansion limits.

These Source-only checks use retained declaration metadata. Real provider
admission and Reference/native behavior have separate qualification gates.
"""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load
from surface.tests.component.pattern_scope_support import binding_names
from surface.tests.component.test_failure_scope_experiment import library as lossless_library

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/pattern-scope-composition'


class PatternScopeComposition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        receipt = json.loads(gzip.decompress((ROOT /
            'docs/research/results/surface-count-resource/prerequisites.json.gz').read_bytes()))
        cls.reader = json.loads(next(row['stdout'] for row in receipt['commands']
            if row['label'] == 'legacy-provider-snapshot'))['interface']
        cls.packet = json.loads((HERE / 'cases.json').read_text())

    def library(self):
        return Provider(HERE / 'providers/reader.vive', deepcopy(self.reader))

    def source(self, name):
        return load(HERE / name, self.library())

    def test_frozen_case_inventory_and_historical_migration_stay_distinct(self):
        self.assertEqual(len(self.packet['cases']), 20)
        self.assertEqual(self.packet['pending_cases'], [])
        old = json.loads((ROOT / 'surface/tests/pattern-bindings/rejections.json').read_text())
        case = next(x for x in old['cases'] if x['id'] == 'using-in-unrelated-function')
        migrated = (HERE / 'sources/migration/using-in-unrelated-function.vive').read_text()
        self.assertEqual(migrated, case['source'])
        self.assertEqual(case['expected'], dict(status='rejected', code='S_SCOPE'))
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'candidate.vive'; path.write_text(migrated)
            for checked in (load(path, lossless_library()), check(migrated, lossless_library())):
                self.assertIn('n', binding_names(checked, None, 'scalar_guard'))
                self.assertTrue(checked.observation['failure_scope_report']['ownership_checked'])
                for style in ('inline', 'shared'):
                    core, positions = export(checked, 'run', calls=style)
                    self.assertTrue(core and positions)

    def test_called_unused_and_retained_helpers_recheck_and_lower_both_ways(self):
        for policy in ('keep', 'replace'):
            checked = self.source(f'sources/reader/{policy}.vive')
            explicit = self.source(f'sources/reader-match/{policy}.vive')
            self.assertEqual(checked.api(), explicit.api())
            self.assertTrue(checked.observation['failure_scope_report']['ownership_checked'])
            self.assertTrue(checked.observation['failure_scope_report']['public_admission'])
            self.assertIn('n', binding_names(checked, None, 'unused_guard'))
            for entry in ('via_plain', 'via_read'):
                for style in ('inline', 'shared'):
                    text, mapping = export(checked, entry, calls=style)
                    self.assertIn('call close_reader ', text)
                    self.assertTrue(mapping)

    def test_imported_constructor_and_fallback_keep_their_qualified_identity(self):
        checked = self.source('sources/modules/entry.vive')
        self.assertIn('choices.fallback', checked.functions['helpers.guard']['calls'])
        self.assertNotIn('fallback', checked.functions['helpers.guard']['calls'])
        self.assertIn('n', binding_names(checked, 'helpers', 'unused'))
        self.assertEqual(checked.functions['helpers.unused']['parameters'][0][1], 'choices.Read')
        for style in ('inline', 'shared'):
            text, mapping = export(checked, 'run', calls=style)
            self.assertIn('call close_reader ', text)
            self.assertTrue({'entry.vive', 'worker.vive', 'helpers.vive', 'choices.vive'}.issuperset(
                {m['source'] for m in mapping}))
            self.assertIn('helpers.vive', {m['source'] for m in mapping})

    def test_historical_same_function_packet_and_current_custody_frontiers(self):
        # C12's old oracle remains frozen. #316 adopts that exact Source via a
        # separate migration contract instead of rewriting historical evidence.
        case = next(c for c in self.packet['cases'] if c['id'] == 'C12-same-function-mix')
        self.assertEqual(case['expected']['code'], 'S_SCOPE')
        checked = self.source(case['source'])
        self.assertEqual(len(checked.functions), 11)
        self.assertTrue(checked.observation['failure_scope_report']['ownership_checked'])
        for label in ('C13-owning-pattern',
                      'C15-ambient-edit-owner-loss', 'C16-nonterminal-else', 'C19-unused-helper-name'):
            case = next(c for c in self.packet['cases'] if c['id'] == label)
            with self.subTest(case=label), self.assertRaises(Diagnostic) as caught:
                self.source(case['source'])
            self.assertEqual(caught.exception.code, case['expected']['code'])

    def test_cumulative_raw_pattern_budget(self):
        with self.assertRaises(Diagnostic) as caught:
            self.source('sources/budgets/raw-over/entry.vive')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('pattern snapshots', caught.exception.message)

    def test_private_normalized_helpers_still_pay_the_shared_scope_budget(self):
        with self.assertRaises(Diagnostic) as caught:
            self.source('sources/budgets/normalized-over/entry.vive')
        self.assertEqual(caught.exception.code, 'S_LIMIT')
        self.assertIn('failure-scope expansion', caught.exception.message)

    def test_unused_mixed_functions_outside_the_initial_placement_still_refuse(self):
        base = (HERE / 'sources/reader/keep.vive').read_text()
        pattern = 'Ok(v) := choose(flag) else { return Err(0); }'
        scope = 'using keep owner := open_reader(); done := close_reader(owner)?;'
        bodies = [
            pattern + scope + 'return Ok(Total(v));',
            scope + pattern + 'return Ok(Total(v));',
            'Ok(v) := choose(flag) else {' + scope + 'return Err(0); } return Ok(Total(v));',
            pattern + 'while false {' + scope + '} return Ok(Total(v));',
        ]
        for body in bodies:
            with self.subTest(body=body), tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / 'candidate.vive'
                path.write_text(base + '\nunused_mixed(flag:Bool)->Result[Total,Code]{' + body + '}\n')
                with self.assertRaises(Diagnostic) as caught:
                    load(path, self.library())
                self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_pattern_only_file_and_control_paths_emit_identical_products(self):
        path = ROOT / 'surface/spec/examples/pattern-bindings.vive'
        source = path.read_text()
        normal = load(path)
        control = load(path, source=source, source_profile='control')
        self.assertEqual(normal.api(), control.api())
        for style in ('inline', 'shared'):
            self.assertEqual(export(normal, 'main', calls=style), export(control, 'main', calls=style))

    def test_payload_scope_and_qualified_fallback_are_checked_even_in_private_helpers(self):
        path = HERE / 'sources/modules/entry.vive'
        helper = (path.parent / 'helpers.vive').read_text()
        for old, new, code in (('Yes(n) := x', 'Yes(_) := x', 'S_NAME'),
                               ('return c.fallback();', 'return fallback();', 'S_NAME'),
                               ('Yes(n) := x', 'Missing(n) := x', 'S_MATCH')):
            with self.subTest(mutation=new):
                self.assertEqual(helper.count(old), 1)
                with tempfile.TemporaryDirectory() as temporary:
                    directory = Path(temporary)
                    for unit in path.parent.glob('*.vive'):
                        text = helper.replace(old, new) if unit.name == 'helpers.vive' else unit.read_text()
                        (directory / unit.name).write_text(text)
                    with self.assertRaises(Diagnostic) as caught:
                        load(directory / path.name, self.library())
                    self.assertEqual(caught.exception.code, code)
                    self.assertEqual(caught.exception.token.source, 'helpers.vive')

    def test_under_budget_private_helpers_still_check_their_selected_payloads(self):
        path = HERE / 'sources/budgets/normalized-over/entry.vive'
        # Drop one imported helper, preserving the other three in full.
        source = path.read_text().replace('import snap3 as d;\n', '')
        self.assertNotEqual(source, path.read_text())
        checked = load(path, self.library(), source=source)
        self.assertIn('snap0.guard', checked.functions)
        self.assertIn('snap2.guard', checked.functions)
        self.assertTrue(checked.observation['failure_scope_report']['ownership_checked'])


if __name__ == '__main__': unittest.main()
