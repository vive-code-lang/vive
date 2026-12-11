"""Normal byte context/edit routes retain source checks and target boundaries."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, bind_inputs, load, request
from surface.tools import context, edit, export_groups

ROOT = Path(__file__).resolve().parents[3]
HERE = ROOT / 'surface/tests/libraries/borrowed-bytes'
SOURCE = 'module byte_tools;pub run(view input:Bytes)->Bool{return true;}\n'


class NormalByteTools(unittest.TestCase):
    def test_context_reports_exact_readonly_access_for_public_and_private_entries(self):
        source = ('module byte_tools;helper(view input:Bytes)->Bool{return true;}'
                  'pub run(view input:Bytes)->Bool{return helper(input);}')
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'source.vive'
            path.write_text(source)
            for entry in ('run', 'helper'):
                result = context.inspect(path, entry)
                self.assertEqual(result['profile'], 'scalar-0-readonly-bytes')
                self.assertEqual(result['functions'][entry]['parameters'], [['input', 'Bytes', 'view']])
                self.assertEqual(result['boundaries']['core_admission'], 'not-run')
            with self.assertRaises(edit.EditError) as error:
                context.inspect(path, 'missing')
            self.assertEqual(error.exception.code, 'E_ENTRY')

    def test_ordinary_body_edits_preserve_view_signature_mode_and_stale_refusal(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'source.vive'
            path.write_text(SOURCE)
            path.chmod(0o640)
            original = edit.inspect(path, 'run')
            self.assertEqual(original['profile'], 'scalar-0-readonly-bytes')
            applied = edit.apply(path, 'run', original['revision'], '{return false;}')
            self.assertNotEqual(applied['revision'], original['revision'])
            current = path.read_bytes()
            with self.assertRaises(edit.EditError) as error:
                edit.apply(path, 'run', original['revision'], '{return true;}')
            self.assertEqual(error.exception.code, 'E_STALE')
            with self.assertRaises(Diagnostic) as error:
                edit.apply(path, 'run', applied['revision'], '{saved:=input;return true;}')
            self.assertEqual(error.exception.code, 'S_VIEW')
            self.assertEqual(path.read_bytes(), current)
            self.assertEqual(path.stat().st_mode & 0o777, 0o640)
            self.assertFalse(list(path.parent.glob('.*.tmp')))

    def test_window_body_spans_do_not_reparse_through_the_closed_control(self):
        source = (HERE / 'window-outcomes/source.vive').read_text()
        opening, closing = edit.body_span(source, 'run')
        self.assertTrue(source[opening:closing].startswith('{'))
        self.assertTrue(source[opening:closing].endswith('}'))
        self.assertIn('input[first..last]', source[opening:closing])

    def test_wrong_borrowed_input_format_names_the_source_parameter(self):
        with self.assertRaises(Diagnostic) as err:
            request('run', path='byte_tools.vive', source=SOURCE, entry='run', inputs=['span:1'])
        self.assertIn('input expects hex:', err.exception.message)

    def test_bad_framed_inputs_are_located_at_the_selected_entry(self):
        source = 'fn start x:word -> y:word = x\nfn size src:bytes -> n:word = src.len\n'
        for command, entry, inputs, line in [('run', 'size', [], 2), ('run', 'size', ['hex:0'], 2),
                                             ('emit-core', 'start', [-1], 1)]:
            with self.subTest(inputs=inputs), self.assertRaises(Diagnostic) as error:
                request(command, path='frame.vive', source=source, entry=entry, inputs=inputs)
            self.assertEqual((error.exception.code, error.exception.token.line), ('S_INPUT', line))

    def test_typed_run_reports_stores_on_both_exits(self):
        source = """module edits;
domain Byte = 0..255;
domain Index = 0..10;
pub write(edit data:Bytes, index:Index, flag:Bool) -> Bool {
    data[0] = Byte(7);
    return flag && Byte(data[index]) == 7;
}
"""

        def run(index):
            return request('run', path='edits.vive', source=source, entry='write',
                           inputs=['hex:00', index, True])['observation']

        self.assertEqual(run(0), dict(status='ok', value=True, mutableBytes=[[7]]))
        self.assertEqual(run(1), dict(status='trap', mutableBytes=[[7]]))
        self.assertEqual(run(11), dict(status='trap', mutableBytes=[[0]]))

    def test_grouped_views_report_the_declared_access(self):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'source.vive'
            path.write_text(SOURCE)
            with self.assertRaises(Diagnostic) as error:
                bind_inputs(load(path), 'run', [])
            self.assertEqual(error.exception.code, 'S_VIEW')
            plan = export_groups.prepare(path, ['run'])
            self.assertEqual(plan['manifest']['entries'][0]['api']['functions']['run']['access'],
                             {'input': 'view'})
            path.write_text(SOURCE.replace('view input', 'edit input'))
            plan = export_groups.prepare(path, ['run'])
            self.assertEqual(plan['manifest']['entries'][0]['api']['functions']['run']['access'],
                             {'input': 'edit'})


if __name__ == '__main__':
    unittest.main()
