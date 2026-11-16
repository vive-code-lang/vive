"""Direct task record values retain ordinary nested value snapshots."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check, export
from surface.tests.task_dispatch import worker_headers

PACKET=Path(__file__).resolve().parents[1]/'concurrency/record-workers'

class RecordWorkers(unittest.TestCase):
    def setUp(self):self.source=(PACKET/'source.vive').read_text()

    def test_direct_nested_records_use_three_complete_result_cells(self):
        model=check(self.source)
        for worker in ('left', 'right'):
            self.assertEqual(model.functions[worker]['result'], 'Frame')
        records = model.observation['records']
        self.assertEqual(records['Frame'], [['point', 'Point'], ['mark', 'Work']])
        self.assertEqual(records['Point'], [['value', 'Work'], ['ready', 'Bool']])
        for calls in ('inline', 'shared'):
            core, _ = export(model, 'run', calls=calls)
            workers=worker_headers(core)
            self.assertEqual([s.count('?:word') for s in workers],[3,3])

    def test_equal_leaf_layout_does_not_replace_nominal_identity(self):
        source=self.source.replace('record Frame { point:Point; mark:Work; }','record Frame { point:Point; mark:Work; }\nrecord Other { point:Point; mark:Work; }')
        source=source.replace('foreground := left(','foreground:Other := left(')
        with self.assertRaises(Diagnostic) as caught:check(source)
        self.assertEqual(caught.exception.code,'S_TYPE')

    def test_known_copyable_record_capture_composes_with_record_outputs(self):
        source=self.source.replace('left(value:Work,flag:Bool)','left(value:Work,flag:Bool,copy:Frame)').replace('    scope jobs {','    prepared := Frame(Point(1,true),0);\n    scope jobs {').replace('foreground := left(n,front);','foreground := left(n,front,prepared);')
        model=check(source)
        core,_=export(model, 'run')
        self.assertIn('parallel ',core)

    def test_existing_copyable_destructuring_composes_after_await(self):
        source=self.source.replace('        checked:Work := Work(Small(guard));','        (point,mark) := foreground;\n        checked:Work := Work(Small(guard));').replace('foreground.point.value*4+foreground.mark*2','point.value*4+mark*2').replace('if foreground.point.ready','if point.ready')
        check(source)
