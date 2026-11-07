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
from unittest.mock import patch

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import probe, walk
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.ownership import check_ownership
from surface.compiler.shared import emit_shared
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

    def setUp(self):
        guard = patch('subprocess.Popen', side_effect=AssertionError('Source-only check launched a process'))
        guard.start(); self.addCleanup(guard.stop)

    def library(self):
        return CoreLibrary(HERE / 'providers/reader.vive', deepcopy(self.reader))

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
            for checked in (load(path, lossless_library()), probe(migrated, lossless_library())):
                self.assertIn('n', {b.name for b in checked.functions['scalar_guard'].bindings})
                self.assertTrue(checked.failure_scope_report['ordinary_custody_rechecked'])
                Emitter(checked).program_export('run'); emit_shared(checked, 'run')

    def test_called_unused_and_retained_helpers_recheck_and_lower_both_ways(self):
        for policy in ('keep', 'replace'):
            checked = self.source(f'sources/reader/{policy}.vive')
            explicit = self.source(f'sources/reader-match/{policy}.vive')
            self.assertEqual(checked.api(), explicit.api())
            self.assertTrue(checked.failure_scope_report['ordinary_custody_rechecked'])
            self.assertTrue(checked.failure_scope_report['public_admission'])
            self.assertIn('n', {b.name for b in checked.functions['unused_guard'].bindings})
            for fn in checked.functions.values():
                self.assertEqual(len(fn.bindings), len({id(b) for b in fn.bindings}))
                self.assertFalse(any(n.kind in ('pattern_bind', 'failure_scope') for n in walk(fn.body)))
            check_ownership(deepcopy(checked))
            for entry in ('via_plain', 'via_read'):
                for text, mapping in (Emitter(checked).program_export(entry), emit_shared(checked, entry)):
                    self.assertIn('call close_reader ', text)
                    self.assertTrue(mapping)

    def test_imported_constructor_and_fallback_keep_their_qualified_identity(self):
        checked = self.source('sources/modules/entry.vive')
        self.assertIn('choices.fallback', checked.calls['helpers.guard'])
        self.assertNotIn('fallback', checked.calls['helpers.guard'])
        self.assertIn('n', {b.name for b in checked.functions['helpers.unused'].bindings})
        self.assertEqual(str(checked.functions['helpers.unused'].parameter_types[0].root().name), 'choices.Read')
        for text, mapping in (Emitter(checked).program_export('run'), emit_shared(checked, 'run')):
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
        self.assertTrue(checked.failure_scope_report['ordinary_custody_rechecked'])
        for label in ('C13-owning-pattern',
                      'C15-ambient-edit-owner-loss', 'C16-nonterminal-else', 'C19-unused-helper-name'):
            case = next(c for c in self.packet['cases'] if c['id'] == label)
            with self.subTest(case=label), self.assertRaises(Diagnostic) as caught:
                self.source(case['source'])
            self.assertEqual(caught.exception.code, case['expected']['code'])

    def test_cumulative_raw_budget_refuses_before_any_snapshot_allocation(self):
        with patch('surface.compiler.pattern_bindings.raw_clone',
                   side_effect=AssertionError('allocated an over-budget raw snapshot')) as clone:
            with self.assertRaises(Diagnostic) as caught:
                self.source('sources/budgets/raw-over/entry.vive')
            self.assertEqual(caught.exception.code, 'S_LIMIT')
            self.assertIn('pattern snapshots', caught.exception.message)
            clone.assert_not_called()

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

    def test_pattern_only_fast_path_keeps_normal_api_and_emission(self):
        from surface.compiler.frontend import Checked
        source = (ROOT / 'surface/spec/examples/pattern-bindings.vive').read_text()
        ordinary, through_probe = Checked(source), probe(source)
        self.assertEqual(ordinary.api(), through_probe.api())
        self.assertEqual(Emitter(ordinary).program_export('main'),
                         Emitter(through_probe).program_export('main'))
        self.assertEqual(emit_shared(ordinary, 'main'), emit_shared(through_probe, 'main'))

    def test_guard_removal_without_raw_preservation_loses_the_selected_name(self):
        from surface.compiler.failure_scopes import walk as original_walk
        def hide_raw_patterns(value):
            yield from (node for node in original_walk(value) if node.kind != 'pattern_bind')
        # Omit snapshot selection while retaining ordinary private planning and
        # cleaning. This recreates the guard-only change: selected names become
        # arm-local on the final normal check.
        with patch('surface.compiler.failure_scopes.walk', side_effect=hide_raw_patterns):
            with self.assertRaises(Diagnostic) as caught:
                self.source('sources/reader/keep.vive')
        self.assertEqual(caught.exception.code, 'S_NAME')

    def test_aliasing_private_typed_syntax_is_refused_by_ordinary_rechecking(self):
        with patch('surface.compiler.pattern_bindings.raw_clone', side_effect=lambda value: value):
            with self.assertRaises(Diagnostic) as caught:
                self.source('sources/reader/keep.vive')
        self.assertEqual(caught.exception.code, 'S_RESULT')

    def test_qualified_constructor_metadata_is_required_after_private_planning(self):
        from surface.compiler.pattern_bindings import raw_clone
        def omit_constructor(value):
            copied = raw_clone(value)
            for node in walk(copied):
                node.constructor = None
            return copied
        with patch('surface.compiler.pattern_bindings.raw_clone', side_effect=omit_constructor):
            with self.assertRaises(Diagnostic) as caught:
                self.source('sources/modules/entry.vive')
        self.assertEqual(caught.exception.code, 'S_NAME')

    def test_normalized_budget_case_reaches_its_intended_guard(self):
        # All source/parser/private-pattern limits still run. Disabling only
        # scope-node charging admits this bad control, distinguishing the
        # intended shared limit from an unrelated parser refusal.
        with patch('surface.compiler.failure_scopes._Expand.charge', return_value=None):
            admitted_bad_control = self.source('sources/budgets/normalized-over/entry.vive')
        self.assertTrue(admitted_bad_control.failure_scope_report['ordinary_custody_rechecked'])


if __name__ == '__main__': unittest.main()
