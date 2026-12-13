"""Byte-view access in context, body editing, grouped exports and host calls."""
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, bind_inputs, load, request
from surface.tools import context, edit, export_groups

SOURCE = 'pub fn run(input:bytes):bool\n  return true\n'


class NormalByteTools(unittest.TestCase):
    def setUp(self):
        self.path = Path(self.enterContext(tempfile.TemporaryDirectory())) / 'source.vive'
        self.path.write_text(SOURCE)

    def test_context_reports_readonly_access_for_public_and_private_entries(self):
        self.path.write_text('fn helper(input:bytes):bool => true\n' +
                             SOURCE.replace('return true', 'return helper(input)?'))
        for entry in ('run', 'helper'):
            result = context.inspect(self.path, entry)
            self.assertEqual(result['functions'][entry]['parameters'], [['input', 'bytes', 'read']])
            self.assertEqual(result['boundaries']['core_admission'], 'checked')
        with self.assertRaises(edit.EditError) as error:
            context.inspect(self.path, 'missing')
        self.assertEqual(error.exception.code, 'E_ENTRY')

    def test_body_edits_preserve_view_signature_mode_and_stale_refusal(self):
        self.path.chmod(0o640)
        original = edit.inspect(self.path, 'run')
        applied = edit.apply(self.path, 'run', original['revision'], '  return false')
        current = self.path.read_bytes()
        with self.assertRaises(edit.EditError) as error:
            edit.apply(self.path, 'run', original['revision'], '  return true')
        self.assertEqual(error.exception.code, 'E_STALE')
        with self.assertRaisesRegex(Diagnostic, 'expected mutbytes'):
            edit.apply(self.path, 'run', applied['revision'], '  input[0] = 1\n  return true')
        self.assertEqual(self.path.read_bytes(), current)
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o640)
        self.assertFalse(list(self.path.parent.glob('.*.tmp')))

    def test_window_body_span_stops_before_the_next_function(self):
        source = ('pub fn run(input:bytes,\n'
                  '           first last:word\n'
                  '):word\n'
                  '  return (input[first..last].len\n)\n'
                  'pub fn peek(input:bytes):word => input[0]\n')
        start, end = edit.body_span(source, 'run')
        self.assertEqual(source[start:end], '  return (input[first..last].len\n)')

    def test_wrong_borrowed_input_format_names_the_parameter(self):
        with self.assertRaisesRegex(Diagnostic, 'input expects hex:'):
            request('run', path='byte_tools.vive', source=SOURCE, entry='run', inputs=['span:1'])

    def test_bad_inputs_are_located_at_the_selected_entry(self):
        source = 'pub fn start(x:word):word => x\npub fn size(src:bytes):word => src.len\n'
        for command, entry, inputs, line in [('run', 'size', [], 2), ('run', 'size', ['hex:0'], 2),
                                             ('emit-core', 'start', [-1], 1)]:
            with self.subTest(inputs=inputs), self.assertRaises(Diagnostic) as error:
                request(command, path='frame.vive', source=source, entry=entry, inputs=inputs)
            self.assertEqual((error.exception.code, error.exception.token.line), ('S_INPUT', line))

    def test_typed_run_reports_stores_on_both_exits(self):
        source = """domain Index = 0..=10
pub fn write(edit data:mutbytes, index:Index, flag:bool):bool
  data[0] = 7
  return flag && data[index] == 7
"""

        def run(index):
            return request('run', path='edits.vive', source=source, entry='write',
                           inputs=['hex:00', index, True])['observation']

        self.assertEqual(run(0), dict(status='ok', result=True, mutableBytes=[[7]]))
        self.assertEqual(run(1), dict(status='err', result=None, mutableBytes=[[7]]))
        with self.assertRaisesRegex(Diagnostic, 'outside Index'):
            run(11)

    def test_grouped_exports_retain_the_borrowed_carrier(self):
        with self.assertRaises(Diagnostic) as error:
            bind_inputs(load(self.path), 'run', [])
        self.assertEqual(error.exception.code, 'S_INPUT')
        for arg, carrier in [('input:bytes', 'bytes'), ('edit input:mutbytes', 'mutbytes')]:
            self.path.write_text(SOURCE.replace('input:bytes', arg))
            plan = export_groups.prepare(self.path, ['run'])
            fn, = plan['manifest']['entries'][0]['api']['functions']
            self.assertIn('input:' + carrier, fn['frame'])
