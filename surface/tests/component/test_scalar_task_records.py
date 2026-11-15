"""Direct task record values retain ordinary nested value snapshots."""
from pathlib import Path
import unittest
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.model import RecordType
from surface.compiler.shared import emit_shared

PACKET=Path(__file__).resolve().parents[1]/'concurrency/record-workers'

class RecordWorkers(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_direct_nested_records_use_three_complete_result_cells(self):
        model=Checked(self.source)
        binding=model.functions['run'].body[-1].value.foreground
        self.assertIsInstance(binding.type.root().name,RecordType)
        self.assertEqual(binding.type.root().name.leaf_types,('Work','Bool','Work'))
        for emit in (lambda:Emitter(model).program_export('run'),lambda:emit_shared(model,'run')):
            core,_=emit()
            workers=[s for s in core.splitlines() if s.startswith('private proc surface_task_')]
            self.assertEqual([s.count('?:word') for s in workers],[3,3])

    def test_equal_leaf_layout_does_not_replace_nominal_identity(self):
        source=self.source.replace('record Frame { point:Point; mark:Work; }','record Frame { point:Point; mark:Work; }\nrecord Other { point:Point; mark:Work; }')
        source=source.replace('foreground := left(','foreground:Other := left(')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_compound_capture_stays_outside_the_scalar_task_profile(self):
        source=self.source.replace('left(value:Work,flag:Bool)','left(value:Work,flag:Bool,copy:Frame)').replace('    scope jobs {','    prepared := Frame(Point(1,true),0);\n    scope jobs {').replace('foreground := left(n,front);','foreground := left(n,front,prepared);')
        with self.assertRaises(Diagnostic) as caught:Checked(source)
        self.assertEqual(caught.exception.code,'S_UNSUPPORTED')
        self.assertIn('scalar inputs',caught.exception.message)

    def test_existing_copyable_destructuring_composes_after_await(self):
        source=self.source.replace('        checked:Work := Work(Small(guard));','        (point,mark) := foreground;\n        checked:Work := Work(Small(guard));').replace('foreground.point.value*4+foreground.mark*2','point.value*4+mark*2').replace('if foreground.point.ready','if point.ready')
        Checked(source)
