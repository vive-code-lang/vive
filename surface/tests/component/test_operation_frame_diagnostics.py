"""Repair context identifies differing obligations without suggesting disposal."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic
from surface.compiler.modules import load
from surface.tests.component import test_operation_nested_compatibility as compatibility


class OperationFrameDiagnostics(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        compatibility.OperationNestedCompatibility.setUpClass()
        cls.control = compatibility.OperationNestedCompatibility()

    def reject(self, source, library=None):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'client.vive'; path.write_text(source)
            with self.assertRaises(Diagnostic) as caught:
                load(path, library or self.control.library(), experimental_nested=True)
            return caught.exception.record()

    def test_distinct_word_roles_report_both_differences_and_the_earlier_return(self):
        source = ('module diagnose; finish = core.fixture_choice() {\n'
                  '  fixture_choice() { a := 1; return(a); }\n'
                  '  else { b := 2; return(b); }\n}')
        result = self.reject(source)
        self.assertEqual(result['code'], 'S_TREE_RETURN')
        self.assertEqual((result['line'], result['source']), (3, 'client.vive'))
        self.assertEqual(result['details'], dict(kind='outer-exit-frame-mismatch', exit='ok',
            previous_return=dict(line=2, column=30, source='client.vive'),
            only_previous=[dict(name='a', core_type='word', anchor=None)],
            only_here=[dict(name='b', core_type='word', anchor=None)]))
        self.assertEqual(json.loads(json.dumps(result)), result)

    def test_pending_resource_difference_preserves_type_and_exact_anchor(self):
        source = ('module diagnose; finish = core.late_ack() {\n'
                  '  recycle() { return(next); } else { return(); }\n}')
        result = self.reject(source)
        self.assertEqual(result['details']['only_previous'],
                         [dict(name='next', core_type='Ready', anchor='slot')])
        self.assertEqual(result['details']['only_here'], [])
        self.assertEqual(result['details']['exit'], 'ok')
        self.assertNotIn('drop', json.dumps(result))


if __name__ == '__main__':
    unittest.main()
