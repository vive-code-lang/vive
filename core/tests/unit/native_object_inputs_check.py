"""Saved link-input/parser and mocked cache checks; never invoke a compiler."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

CORE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CORE / 'tools'))
import native_objects


class LinkInputs(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix='vive link inputs ')
        self.addCleanup(directory.cleanup)
        self.work = Path(directory.name)
        self.staging = self.work / 'staging'
        self.staging.mkdir()

    def file(self, name, content=b'input'):
        path = self.work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
        return path

    def read(self, text):
        binary = self.staging / 'link'
        binary.with_suffix('.trace').write_text(text)
        binary.with_suffix('.ld').write_text('client:\n')
        with patch.object(native_objects.sys, 'platform', 'linux'):
            return native_objects._link_dependencies(binary, self.work)

    def test_gnu_trace_tracks_selected_archive_and_startup_paths_with_spaces(self):
        archive = self.file('actual library/libscore.a', b'!<arch>\n')
        startup = self.file('toolchain/startup object.o')
        dso = self.file('system library.so')
        # The compiler already removed its temporary object by the return.
        temporary = self.staging / 'temporary.o'
        actual = self.read(f'{startup}\n{temporary}\n{archive}\n'
                           f'({archive})worker.o\n{dso}\n{archive}\n')
        self.assertEqual(actual, [startup, archive, dso])

    def test_lld_thin_members_are_inputs_but_embedded_members_are_not(self):
        regular = self.file('ordinary.a', b'!<arch>\n')
        thin = self.file('thin library/archive.a', b'!<thin>\n')
        member = self.file('thin library/member object.o')
        self.file('embedded.o', b'unrelated loose file')
        self.assertEqual(self.read(f'{regular}(embedded.o)\n'
                                   f'{thin}(member object.o)\n'),
                         [regular, thin, member])
        member.unlink()
        with self.assertRaisesRegex(ValueError, 'missing thin archive'):
            self.read(f'{thin}(member object.o)\n')

    def test_literal_parentheses_and_unknown_trace_fail_closed(self):
        literal = self.file('literal(name).o')
        self.assertEqual(self.read(str(literal)+'\n'), [literal])
        archive = self.file('ambiguous.a', b'!<arch>\n')
        self.file('ambiguous.a(member.o)')
        with self.assertRaisesRegex(ValueError, 'ambiguous'):
            self.read(f'{archive}(member.o)\n')
        for text in ['', 'unsupported linker trace\n', 'missing-input.o\n']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                self.read(text)

    def test_dotdot_does_not_hide_a_persistent_input_as_staging(self):
        archive = self.file('selected.a', b'!<arch>\n')
        path = self.staging / '..' / archive.name
        inputs = self.read(str(path)+'\n')
        self.assertEqual([p.resolve() for p in inputs], [archive.resolve()])

    def test_library_selection_when_depfile_omits_archive(self):
        source = self.file('main.c', b'int main(void);\n')
        archive = self.file('selected libraries/libscore.a', b'!<arch>\nfirst')
        output = self.work / 'main'
        calls = []

        def command(binary):
            return [sys.executable, source, '-lscore', '-o', binary]

        def link(argv, *, cwd, env, stdout, check):
            calls.append(argv)
            self.assertEqual(argv.count('--trace'), 2)
            binary = Path(argv[argv.index('-o')+1])
            selected = Path(env['LIBRARY_PATH']) / archive.name
            binary.write_bytes(selected.read_bytes())
            Path(str(binary)+'.d').write_text('client: main.c\n')
            # Model the original GNU omission: no archive in the ld depfile.
            Path(str(binary)+'.ld').write_text('client:\n')
            stdout.write((str(selected)+'\n'+str(binary.parent/'temporary.o')+'\n').encode())
            return subprocess.CompletedProcess(argv, 0)

        with patch.object(native_objects.sys, 'platform', 'linux'), \
                patch.dict(os.environ, LIBRARY_PATH=str(archive.parent)), \
                patch.object(native_objects.subprocess, 'run', side_effect=link):
            self.assertTrue(native_objects.build_client(output, command, cwd=self.work))
            self.assertFalse(native_objects.build_client(output, command, cwd=self.work))
            archive.write_bytes(b'!<arch>\nchanged-selected-member')
            self.assertTrue(native_objects.build_client(output, command, cwd=self.work))
            self.assertFalse(native_objects.build_client(output, command, cwd=self.work))
            self.assertEqual(output.read_bytes(), archive.read_bytes())
            other = self.file('alternate/libscore.a', b'!<arch>\nalternate')
            os.environ['LIBRARY_PATH'] = str(other.parent)
            self.assertTrue(native_objects.build_client(output, command, cwd=self.work))
        self.assertEqual(len(calls), 3)
        self.assertEqual(output.read_bytes(), other.read_bytes())
        receipt = json.loads((self.work/'.vive/main.build.json').read_text())
        self.assertIn(str(other), receipt['files'])

    def test_darwin_dependency_info_still_uses_its_recorded_inputs(self):
        source = self.file('main.c')
        archive = self.file('selected library.a', b'!<arch>\nfirst')
        output = self.work / 'main'

        def link(argv, *, cwd, env, stdout, check):
            self.assertNotIn('--trace', argv)
            self.assertIn('-dependency_info', argv)
            self.assertIsNone(stdout)
            binary = Path(argv[argv.index('-o')+1])
            binary.write_bytes(archive.read_bytes())
            Path(str(binary)+'.d').write_text('client: main.c\n')
            Path(str(binary)+'.ld').write_bytes(b'\x10'+str(archive).encode()+b'\0')
            return subprocess.CompletedProcess(argv, 0)

        with patch.object(native_objects.sys, 'platform', 'darwin'), \
                patch.object(native_objects.subprocess, 'run', side_effect=link):
            command = lambda p: [sys.executable, source, '-o', p]
            self.assertTrue(native_objects.build_client(output, command, cwd=self.work))
            self.assertFalse(native_objects.build_client(output, command, cwd=self.work))
            archive.write_bytes(b'!<arch>\nchanged')
            self.assertTrue(native_objects.build_client(output, command, cwd=self.work))
        self.assertEqual(output.read_bytes(), archive.read_bytes())

    def test_ignored_trace_does_not_publish_output_or_receipt(self):
        source = self.file('main.c')
        output = self.work / 'main'

        def link(argv, *, cwd, env, stdout, check):
            binary = Path(argv[argv.index('-o')+1])
            binary.write_bytes(b'unqualified output')
            Path(str(binary)+'.d').write_text('client: main.c\n')
            Path(str(binary)+'.ld').write_text('client:\n')
            return subprocess.CompletedProcess(argv, 0)

        with patch.object(native_objects.sys, 'platform', 'linux'), \
                patch.object(native_objects.subprocess, 'run', side_effect=link), \
                self.assertRaisesRegex(ValueError, 'no input trace'):
            native_objects.build_client(output, lambda p: [sys.executable, source, '-o', p],
                                        cwd=self.work)
        self.assertFalse(output.exists())
        self.assertFalse((self.work/'.vive/main.build.json').exists())


if __name__ == '__main__':
    unittest.main()
