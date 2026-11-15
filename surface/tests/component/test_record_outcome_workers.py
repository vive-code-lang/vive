"""Record-bearing outcomes compose only known copyable Source value schemas."""
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.shared import emit_shared

PACKET=Path(__file__).resolve().parents[1]/'concurrency/record-outcome-workers'

class RecordOutcomeWorkers(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_result_and_named_sum_keep_their_distinct_flat_widths(self):
        model=Checked(self.source)
        self.assertEqual(model.functions['left'].result.width,4)
        self.assertEqual(model.functions['right'].result.width,5)
        for emit in (lambda:Emitter(model).program_export('run'),lambda:emit_shared(model,'run')):
            core,_=emit()
            workers=[s for s in core.splitlines() if s.startswith('private proc surface_task_')]
            self.assertEqual(sorted(s.count('?:word') for s in workers),[4,5])

    def test_equal_leaf_layout_does_not_erase_record_payload_identity(self):
        source=self.source.replace('record Frame { point:Point; mark:Work; }','record Frame { point:Point; mark:Work; }\nrecord Other { point:Point; mark:Work; }')
        source=source.replace('reply:Result[Frame,Code] := Ok(built);','reply:Result[Other,Code] := Ok(built);')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_nested_record_payload_match_still_requires_every_alternative(self):
        source=self.source.replace('                    Empty => { return Ok(first+checked); }','')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_MATCH')

    def test_error_contract_cannot_be_reinterpreted_as_parent_launch_error(self):
        source=self.source.replace('        checked:Total := Total(Small(guard));','        ready := foreground?;\n        checked:Total := Total(Small(guard));')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')
