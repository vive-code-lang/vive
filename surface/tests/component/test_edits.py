"""File-level behavior of the experimental editor, independent of lowering."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.compiler.frontend import Diagnostic
from surface.tools import edit

SOURCE = '''// Unicode comment: 柚子 and a fake brace }
module edits;
domain Tiny = 0..10;
inc(n) -> Tiny { return n + 1; }
pub twice(n: Tiny) -> Tiny { return inc(inc(n)); }
'''


class CheckedEdits(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name) / 'source.vive'
        self.path.write_text(SOURCE)
        self.original = self.path.read_bytes()
        self.revision = edit.inspect(self.path, 'inc')['revision']

    def apply(self, body, expected=None):
        return edit.apply(self.path, 'inc', expected or self.revision, body)

    def test_selected_body_only_and_mode_preserved(self):
        self.path.chmod(0o640)
        result = self.apply('{ /* } */ return n + 2; }')
        self.assertEqual(self.path.read_text(), SOURCE.replace('{ return n + 1; }', '{ /* } */ return n + 2; }'))
        self.assertEqual(self.path.stat().st_mode & 0o777, 0o640)
        self.assertNotEqual(result['revision'], self.revision)
        self.assertEqual(result['revision'], edit.inspect(self.path, 'inc')['revision'])

    def test_updated_source_at_limit_remains_inspectable(self):
        small = '{ return n; }'
        updated = self.original.replace(b'{ return n + 1; }', small.encode())
        body = small.replace('{', '{'+' '*(65536-len(updated)), 1)
        result = self.apply(body)
        self.assertEqual(self.path.stat().st_size, 65536)
        self.assertEqual(edit.inspect(self.path, 'inc')['revision'], result['revision'])

    def test_oversized_complete_source_and_utf8_body_refuse_before_replace(self):
        for body in ('{'+' '*65520+' return n; }', '{ /* '+'é'*32760+' */ return n; }'):
            self.assertLessEqual(len(body), 65536)
            with self.subTest(characters=len(body)), patch.object(edit.os, 'replace') as replace:
                with self.assertRaises(Diagnostic) as error:
                    self.apply(body)
                self.assertEqual(error.exception.record()['code'], 'S_LIMIT')
                replace.assert_not_called()
                self.assertEqual(self.path.read_bytes(), self.original)
                self.assertFalse(list(self.path.parent.glob('.*.edit-*')))

    def test_stale_source_is_untouched(self):
        self.path.write_text(SOURCE + '// another author\n')
        before = self.path.read_bytes()
        with self.assertRaises(edit.EditError) as error:
            self.apply('{ return n; }')
        self.assertEqual(error.exception.code, 'E_STALE')
        self.assertEqual(self.path.read_bytes(), before)

    def test_bodyless_binding_cannot_select_or_replace_a_neighbor(self):
        declaration = 'external(n: Tiny) -> Tiny;\n'
        for source in (SOURCE.replace('inc(n)', declaration + 'inc(n)', 1), SOURCE + declaration):
            with self.subTest(declaration_at_end=source.endswith(declaration)):
                self.path.write_text(source)
                original = self.path.read_bytes()
                for operation in (
                    lambda: edit.inspect(self.path, 'external'),
                    lambda: edit.apply(self.path, 'external', edit.revision(original), '{ return n; }'),
                ):
                    with self.assertRaises(edit.EditError) as error:
                        operation()
                    self.assertEqual(error.exception.code, 'E_ENTRY')
                    self.assertEqual(self.path.read_bytes(), original)

    def test_invalid_syntax_type_and_declaration_injection_are_untouched(self):
        for body in ('{ return n + ; }', '{ return true; }', '{ return missing; }',
                     '{ return n;\npub injected() -> Tiny { return 0; }',
                     '{ return n; } pub injected() -> Tiny { return 0; }'):
            with self.subTest(body=body), self.assertRaises(Diagnostic):
                self.apply(body)
            self.assertEqual(self.path.read_bytes(), self.original)

    def test_semantically_invalid_module_can_be_repaired(self):
        self.path.write_text(SOURCE.replace('n + 1', 'missing'))
        context = edit.inspect(self.path, 'inc')
        self.assertEqual(context['validation'], 'surface-check-failed')
        self.apply('{ return n + 1; }', context['revision'])
        self.assertEqual(self.path.read_text(), SOURCE)

    def test_unrelated_error_prevents_publication(self):
        self.path.write_text(SOURCE.replace('inc(inc(n))', 'missing'))
        before = self.path.read_bytes()
        with self.assertRaises(Diagnostic):
            self.apply('{ return n; }', edit.revision(before))
        self.assertEqual(self.path.read_bytes(), before)

    def test_failed_replace_leaves_original_and_no_temporary(self):
        with patch.object(edit.os, 'replace', side_effect=OSError('injected write failure')):
            with self.assertRaises(OSError):
                self.apply('{ return n; }')
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(list(self.path.parent.iterdir()), [self.path])

    def test_outside_edit_during_validation_is_detected(self):
        original_read = edit.read_source
        count = 0
        def read(path):
            nonlocal count
            count += 1
            if count == 2:
                path.write_text(SOURCE + '// outside edit\n')
            return original_read(path)
        with patch.object(edit, 'read_source', side_effect=read):
            with self.assertRaises(edit.EditError) as error:
                self.apply('{ return n; }')
        self.assertEqual(error.exception.code, 'E_STALE')
        self.assertTrue(self.path.read_text().endswith('// outside edit\n'))

    def test_two_processes_cannot_both_apply_same_revision(self):
        processes = []
        for value in (2, 3):
            body = self.path.parent / f'body{value}.txt'
            body.write_text('{ return n + ' + str(value) + '; }')
            processes.append(subprocess.Popen([sys.executable, str(ROOT/'surface/tools/edit.py'),
                'apply', str(self.path), '--entry', 'inc', '--expect', self.revision,
                '--body-file', str(body)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True))
        results = [(p.communicate(timeout=10), p.returncode) for p in processes]
        self.assertEqual(sorted(code for _, code in results), [0, 2])
        loser = next(json.loads(streams[1]) for streams, code in results if code == 2)
        self.assertEqual(loser['code'], 'E_STALE')

    def test_process_exit_before_replace_leaves_original(self):
        program = '''import os,sys
from pathlib import Path
from surface.tools import edit
edit.os.replace = lambda *_: os._exit(79)
edit.apply(Path(sys.argv[1]), 'inc', sys.argv[2], '{ return n; }')
'''
        result = subprocess.run([sys.executable, '-c', program, str(self.path), self.revision], cwd=ROOT, timeout=10)
        self.assertEqual(result.returncode, 79)
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_symlink_and_hardlink_are_rejected(self):
        other = self.path.parent / 'alias.vive'
        other.symlink_to(self.path)
        with self.assertRaises(edit.EditError):
            edit.inspect(other, 'inc')
        other.unlink(); os.link(self.path, other)
        with self.assertRaises(edit.EditError):
            edit.inspect(self.path, 'inc')

    def test_directory_sync_failure_reports_already_applied(self):
        original_sync = edit.os.fsync
        count = 0
        def fsync(fd):
            nonlocal count
            count += 1
            if count == 2:
                raise OSError('injected directory sync failure')
            original_sync(fd)
        with patch.object(edit.os, 'fsync', side_effect=fsync):
            result = self.apply('{ return n; }')
        self.assertEqual(result['status'], 'applied')
        self.assertEqual(result['durability'], 'unconfirmed')
        self.assertIn('{ return n; }', self.path.read_text())


if __name__ == '__main__':
    unittest.main()
