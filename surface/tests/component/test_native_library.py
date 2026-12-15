"""Native bundle publication boundaries, independent of numerical C consumers."""
import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from surface.tools import export_groups, native_library
from surface.tools.cli import main

SOURCE = 'pub fn run(n:word):word\n  return n\n'


class LibraryCaller(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def build(self, source, entries, provider=None, extra=()):
        output = self.root / (source.stem + '-' + '-'.join(entries))
        args = ['build-lib', str(source), '--entries' if len(entries) > 1 else '--entry',
                *entries, '--output', str(output), *extra]
        if provider:
            args += ['--core-library', str(provider)]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(main(args), 0)
        if len(entries) > 1:
            manifest = json.loads((output / 'manifest.json').read_text())
            self.assertEqual([row['entry'] for row in manifest['entries']], entries)
        return output

    def consume(self, library, source, flags=(), *, links=()):
        executable = self.root / 'consumer'
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-I', library, *flags, source,
                        library / 'libvive.so', *links, '-o', executable], check=True)
        subprocess.run([executable], check=True)


class NativeLibraryPublication(unittest.TestCase):
    def project(self, root):
        source=root/'source.vive';source.write_text(SOURCE)
        return source, export_groups.prepare(source,['run'])

    def test_manifest_last_and_payload_permissions(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);_,plan=self.project(root)
            payload=root/'payload';payload.write_bytes(b'payload')
            output=root/'bundle'
            native_library.publish(plan,output,{'library':payload},{'status':'ready'})
            self.assertEqual((output/'library').read_bytes(),b'payload')
            self.assertEqual((output/'library').stat().st_mode & 0o777,0o644)
            self.assertEqual(json.loads((output/'manifest.json').read_text()),{'status':'ready'})
            self.assertFalse((output/'.manifest.pending').exists())

    def test_all_existing_destinations_are_preserved(self):
        for kind in ['file','empty','nonempty','symlink','dangling']:
            with self.subTest(kind=kind),tempfile.TemporaryDirectory() as directory:
                root=Path(directory);_,plan=self.project(root)
                payload=root/'payload';payload.write_bytes(b'source')
                output=root/'bundle'
                if kind=='file':output.write_bytes(b'keep')
                elif kind in ['empty','nonempty']:
                    output.mkdir()
                    if kind=='nonempty':(output/'keep').write_bytes(b'keep')
                else:output.symlink_to(root/('payload' if kind=='symlink' else 'missing'))
                mode=output.lstat().st_mode
                with self.assertRaises(FileExistsError):
                    native_library.publish(plan,output,{'library':payload},{})
                self.assertEqual(output.lstat().st_mode,mode)
                self.assertEqual(payload.read_bytes(),b'source')
                if kind=='file':self.assertEqual(output.read_bytes(),b'keep')
                if kind=='nonempty':self.assertEqual((output/'keep').read_bytes(),b'keep')

    def test_stale_source_never_publishes_bundle(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);source,plan=self.project(root)
            payload=root/'payload';payload.write_bytes(b'source')
            source.write_text(SOURCE.replace('return n','return n+1'))
            with self.assertRaises(export_groups.ExportGroupError) as caught:
                native_library.publish(plan,root/'bundle',{'library':payload},{})
            self.assertEqual(caught.exception.code,'S_STALE')
            self.assertFalse((root/'bundle').exists())

    def test_override_of_bundled_entry_during_publication_is_stale(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with patch.object(Path, 'cwd', return_value=root):
                plan = export_groups.prepare('std/words', ['total'])
            output = root / 'bundle'
            local = root / 'std/words.vive'
            with self.assertRaises(export_groups.ExportGroupError) as error:
                with export_groups.publication(plan, output, plan['manifest']):
                    local.parent.mkdir()
                    local.write_bytes(plan['logical'].read_bytes())
            self.assertEqual(error.exception.code, 'S_STALE')
            self.assertFalse(output.exists())

    def test_marker_failure_retires_only_owned_prefix(self):
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory);_,plan=self.project(root)
            payload=root/'payload';payload.write_bytes(b'source')
            output=root/'bundle'
            def competing_writer(*args):
                (output/'other-writer').write_bytes(b'keep')
                raise OSError('injected publication failure')
            with patch.object(native_library.os,'link',side_effect=competing_writer):
                with self.assertRaises(OSError):
                    native_library.publish(plan,output,{'library':payload},{})
            self.assertEqual(list(output.iterdir()),[output/'other-writer'])
            self.assertEqual((output/'other-writer').read_bytes(),b'keep')

    def test_pending_link_cleanup_cannot_retract_a_completed_bundle(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source, plan = self.project(root)
            output = root / 'bundle'
            with patch.object(Path, 'unlink', side_effect=OSError('cleanup denied')):
                native_library.publish(plan, output, {'payload': source}, {'status': 'ready'})
            self.assertEqual(json.loads((output / 'manifest.json').read_text()), {'status': 'ready'})
            self.assertEqual((output / 'payload').read_bytes(), source.read_bytes())

    def test_invalid_core_symbol_refuses_before_tools(self):
        args=SimpleNamespace(output=Path('/uncreated-bundle'),inputs='[]',core_library=None,
            source_map=None,entries=None,export_name='citrus')
        with patch.object(native_library.sys,'platform','linux'),patch.object(native_library,'command') as tool:
            with self.assertRaisesRegex(ValueError, "starting with 'vive_'"):
                native_library.build(args)
            tool.assert_not_called()

    def test_unsupported_platform_and_specialization_fail_before_tools(self):
        args=SimpleNamespace(output=Path('/uncreated-bundle'),inputs='[]',core_library=None,
            source_map=None,export_name=None)
        with patch.object(native_library.sys,'platform','darwin'),patch.object(native_library,'command') as tool:
            with self.assertRaisesRegex(ValueError,'Linux'):
                native_library.build(args)
            tool.assert_not_called()
        args.inputs='[1]'
        with patch.object(native_library.sys,'platform','linux'),patch.object(native_library,'command') as tool:
            with self.assertRaisesRegex(ValueError,'runtime inputs'):
                native_library.build(args)
            tool.assert_not_called()


if __name__=='__main__':
    unittest.main()
