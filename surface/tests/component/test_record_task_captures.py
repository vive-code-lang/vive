"""Known record captures retain value snapshots and exact Source contracts."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export
from surface.tests.task_dispatch import dispatch_arms

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/record-captures'


class RecordTaskCaptures(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()

    def test_repeated_record_and_literal_captures_have_distinct_leaf_places(self):
        model = check(self.source)
        for entry in ('same', 'distinct'):
            for emit in (lambda: export(model, entry),
                         lambda: export(model, entry, calls="shared")):
                core, _ = emit()
                arms = dispatch_arms(core)
                # Three input leaves, delta and three vacant output leaves.
                self.assertEqual([len(arm)-1 for arm in arms], [7, 7])
                actuals = [slot for arm in arms for slot in arm[1:]]
                self.assertEqual(len(set(actuals)), 14)
                locals_ = {slot.split(':')[0].rstrip('?') for line in core.splitlines()
                           if line.strip().startswith('locals ') for slot in line.split()[1:]}
                self.assertTrue(set(actuals) <= locals_)

    def test_frozen_constructor_nominal_and_access_refusals(self):
        packet = json.loads((PACKET / 'CASES.json').read_text())
        for case in packet['static_controls']:
            source = self.source.replace(case['old'], case['new']) + case.get('append', '')
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                check(source)

    def test_copyable_outcome_construction_composes_with_record_setup(self):
        source = self.source.replace('    shared :=',
            '    reply:Result[Work,Launch] := Ok(n);\n    shared :=', 1)
        self.assertIn('parallel ', export(check(source), 'same', calls="shared")[0])

    def test_record_prelude_composes_with_exact_error_propagation(self):
        source = self.source.replace('    shared :=',
            '    ready := prepare(n)?;\n    shared :=', 1)
        source += '\nprepare(x:Work)->Result[Work,Launch] { return Ok(x); }'
        self.assertIn('parallel ', export(check(source), 'same', calls="shared")[0])

    def test_record_copy_inside_transitive_source_call_uses_existing_rules(self):
        source = self.source.replace('    saved := row;', '    saved := copy(row);')
        source += '\ncopy(row:Frame)->Frame { return row; }'
        model = check(source)
        for entry in ('same', 'distinct'):
            self.assertIn('parallel ', export(model, entry, calls="shared")[0])
