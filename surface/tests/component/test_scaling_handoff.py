"""Post-implementation informed auto/shared integration; Source emission only."""
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

from surface.compiler.call_planning import emit_auto, expansion_counts
from surface.compiler.frontend import Diagnostic, Token
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared

# Match the existing root numeric unittest's Source-only import convention.
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / 'experiments'))
from compiler import compile_source as numeric_check, Diagnostic as NumericDiagnostic

HERE = Path(__file__).resolve().parents[1] / 'build/scaling-handoff'


class ScalingHandoff(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.packet = json.loads((HERE / 'CASES.json').read_text())

    def test_informed_manual_literals_stay_separate_from_emission(self):
        self.assertIn('Post-implementation informed', self.packet['classification'])
        self.assertEqual([(row['input_words'], row['expected'])
                          for row in self.packet['cases']], [
            ([7], dict(status='ok', physical_words=[135])),
            ([250], dict(status='trap', physical_words=[]))])
        # No interpreter or compiler generates these expected values.

    def test_auto_folds_only_leaf_and_preserves_explicit_shared_and_api(self):
        checked = load(HERE / 'source.vive')
        before = json.loads(json.dumps(checked.api('run')))
        shared = emit_shared(checked, 'run', export_name='handoff_run')
        self.assertEqual(expansion_counts(checked, 'run')['run'], 129)
        with patch('surface.compiler.shared.emit_shared', wraps=emit_shared) as selected:
            core, mapping, decision = emit_auto(checked, 'run', export_name='handoff_run')
        selected.assert_called_once_with(checked, 'run', export_name='handoff_run', inline={'leaf'})
        self.assertEqual(decision, self.packet['call_selection'])
        procedure_count = lambda text: len(re.findall(r'^(?:private )?proc ', text, re.M))
        self.assertEqual(procedure_count(shared[0]), 10)
        self.assertEqual(procedure_count(core), 9)
        self.assertIn('private proc surface_fn_9 ', shared[0])  # Explicit leaf.
        self.assertNotIn('proc surface_fn_9 ', core)
        self.assertTrue(mapping)
        self.assertTrue(all(1 <= row['core_line'] <= len(core.splitlines()) for row in mapping))
        self.assertEqual(emit_shared(checked, 'run', export_name='handoff_run'), shared)
        self.assertEqual(checked.api('run'), before)
        self.assertEqual(list(before['functions']), ['run'])

    def test_fold_limit_retries_complete_shared_without_changing_reason(self):
        checked = load(HERE / 'source.vive')
        complete = emit_shared(checked, 'run', export_name='handoff_run')
        attempts = []
        def limited(*args, **kwargs):
            attempts.append(kwargs.get('inline'))
            if kwargs.get('inline'):
                raise Diagnostic('S_LIMIT', 'generated slot budget exceeded', Token('', 1, 1))
            return emit_shared(*args, **kwargs)
        with patch('surface.compiler.shared.emit_shared', side_effect=limited):
            core, mapping, decision = emit_auto(checked, 'run', export_name='handoff_run')
        self.assertEqual(attempts, [{'leaf'}, None])
        self.assertEqual((core, mapping), complete)
        self.assertEqual(decision, self.packet['call_selection'])

    def test_numeric_branch_and_loop_bindings_cannot_escape(self):
        head = 'domain A=0..20; pub fn f(n:A)->A{'
        for body in ['if true{let inner=n;}return inner;',
                     'while n>0{let inner=n;}return inner;']:
            with self.subTest(body=body), self.assertRaises(NumericDiagnostic) as caught:
                numeric_check(head + body + '}')
            self.assertEqual(caught.exception.code, 'E0101')

    def test_numeric_sibling_locals_and_outer_assignment_remain_valid(self):
        numeric_check('domain A=0..20; pub fn f(n:A)->A{var out=n;'
                      'if n>0{let inner=n;out=inner;}else{let inner=A(0);out=inner;}'
                      'while out>0{let inner=out;out=inner-1;}return out;}')

    def test_numeric_nested_shadowing_stays_refused(self):
        for block in ['if true', 'while n>0']:
            with self.subTest(block=block), self.assertRaises(NumericDiagnostic) as caught:
                numeric_check('domain A=0..20; pub fn f(n:A)->A{let outer=n;'
                              + block + '{let outer=n;}return outer;}')
            self.assertEqual(caught.exception.code, 'E0104')

    def test_fold_non_limit_failure_propagates_without_retry(self):
        checked = load(HERE / 'source.vive')
        for error in [Diagnostic('S_TYPE', 'nominal conflict', Token('', 1, 1)),
                      OSError('saved sink unavailable')]:
            with self.subTest(error=type(error).__name__):
                with patch('surface.compiler.shared.emit_shared', side_effect=error) as selected:
                    with self.assertRaises(type(error)) as caught:
                        emit_auto(checked, 'run', export_name='handoff_run')
                self.assertIs(caught.exception, error)
                selected.assert_called_once_with(checked, 'run', export_name='handoff_run', inline={'leaf'})


if __name__ == '__main__':
    unittest.main()
