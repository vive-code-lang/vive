"""Known record captures retain value snapshots and exact Source contracts."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

PACKET = Path(__file__).resolve().parents[1] / 'concurrency/record-captures'


class RecordTaskCaptures(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()

    def test_repeated_record_and_literal_captures_have_distinct_leaf_places(self):
        model = Checked(self.source)
        for entry in ('same', 'distinct'):
            for emit in (lambda: Emitter(model).program_export(entry),
                         lambda: emit_shared(model, entry)):
                core, _ = emit()
                dispatch, = [s.strip() for s in core.splitlines() if s.strip().startswith('parallel ')]
                arms = [s.split() for s in dispatch[9:].split(' -> ')[0].split(' | ')]
                # Three input leaves, delta and three vacant output leaves.
                self.assertEqual([len(arm)-1 for arm in arms], [7, 7])
                actuals = [slot for arm in arms for slot in arm[1:]]
                self.assertEqual(len(set(actuals)), 14)
                self.assertTrue(all(slot.startswith('v') for slot in actuals))

    def test_frozen_constructor_nominal_and_access_refusals(self):
        packet = json.loads((PACKET / 'CASES.json').read_text())
        for case in packet['static_controls']:
            source = self.source.replace(case['old'], case['new']) + case.get('append', '')
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic):
                Checked(source)

    def test_record_prelude_does_not_admit_an_outcome_local(self):
        source = self.source.replace('    shared :=',
            '    reply:Result[Work,Launch] := Ok(n);\n    shared :=', 1)
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_record_prelude_does_not_admit_result_propagation(self):
        source = self.source.replace('    shared :=',
            '    ready := prepare(n)?;\n    shared :=', 1)
        source += '\nprepare(x:Work)->Result[Work,Launch] { return Ok(x); }'
        with self.assertRaises(Diagnostic) as caught:
            Checked(source)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_record_copy_inside_transitive_source_call_uses_existing_rules(self):
        source = self.source.replace('    saved := row;', '    saved := copy(row);')
        source += '\ncopy(row:Frame)->Frame { return row; }'
        model = Checked(source)
        for entry in ('same', 'distinct'):
            self.assertIn('parallel ', emit_shared(model, entry)[0])
