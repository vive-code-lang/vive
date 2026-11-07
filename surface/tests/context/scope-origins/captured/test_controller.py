"""Real-file controller checks with all process and language imports forbidden."""
import builtins
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ATTEMPTS = []


def denied(*args, **kwargs):
    ATTEMPTS.append(str(args[:1]))
    raise RuntimeError('controller pure check attempted a process or language import')


def audit(event, args):
    if event in ('subprocess.Popen', 'os.system', 'os.posix_spawn', 'os.exec', 'socket.connect'):
        denied(event)


sys.addaudithook(audit)
original_import = builtins.__import__


def imports(name, *args, **kwargs):
    if name == 'surface' or name.startswith('surface.'):
        denied(name)
    return original_import(name, *args, **kwargs)


path = Path(__file__).resolve().with_name('check.py')
with patch.object(subprocess, 'Popen', denied), patch.object(builtins, '__import__', imports):
    spec = importlib.util.spec_from_file_location('_origin_controller_pure', path)
    controller = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = controller
    spec.loader.exec_module(controller)


class PureController(unittest.TestCase):
    def test_regular_file_objects_and_refusal(self):
        with tempfile.TemporaryDirectory(prefix='vive-origin-controller-files-') as temporary:
            root = Path(temporary).resolve()
            source = root / 'input.json'
            raw = b'{"independent":true}\n'
            source.write_bytes(raw)
            self.assertEqual(controller.read(source), raw)
            controller.exact(raw, {'bytes': len(raw), 'blob': controller.blob(raw)})
            with self.assertRaises(ValueError):
                controller.exact(raw, {'bytes': True, 'blob': controller.blob(raw)})
            alias = root / 'alias.json'
            alias.symlink_to(source)
            with self.assertRaisesRegex(ValueError, 'redirected input'):
                controller.read(alias)
            with self.assertRaisesRegex(ValueError, 'nonregular input'):
                controller.read(root)

    def test_owned_file_collision_keeps_original(self):
        with tempfile.TemporaryDirectory(prefix='vive-origin-controller-owned-') as temporary:
            root = Path(temporary).resolve()
            fake = controller.Controller.__new__(controller.Controller)
            fake.protected = {}
            fake.report = {'files': []}
            path = root / 'nested/input.json'
            raw = b'{"fixed":1}\n'
            fake.own(path, raw)
            self.assertEqual(path.read_bytes(), raw)
            self.assertEqual(fake.protected[path], raw)
            self.assertEqual(fake.report['files'], [{'path': str(path), 'bytes': len(raw), 'blob': controller.blob(raw)}])
            with self.assertRaisesRegex(ValueError, 'preexisting owned input'):
                fake.own(path, b'{"replacement":2}\n')
            self.assertEqual(path.read_bytes(), raw)

    def test_final_guard_refuses_invocation_link_retarget(self):
        with tempfile.TemporaryDirectory(prefix='vive-origin-controller-link-') as temporary:
            root = Path(temporary).resolve()
            selected = root / 'selected'
            other = root / 'other'
            selected.write_bytes(b'selected interpreter fixture')
            other.write_bytes(b'unselected interpreter fixture')
            invocation = root / 'python'
            invocation.symlink_to(selected)
            fake = controller.Controller.__new__(controller.Controller)
            fake.head = 'a' * 40
            fake.git = lambda *args: (fake.head + '\n').encode() if args == ('rev-parse', 'HEAD') else b''
            fake.protected = {}
            fake.external = {}
            fake.runtime = {'interpreter': {'canonical': str(selected)}}
            fake.interpreter_link = (invocation, controller.link_identity(invocation))
            fake.report = {'guards': []}
            fake.save = lambda: None
            fake.guard('unchanged', full_external=True)
            invocation.unlink()
            invocation.symlink_to(other)
            with self.assertRaisesRegex(ValueError, 'interpreter invocation link changed'):
                fake.guard('final', full_external=True)
            self.assertEqual(len(fake.report['guards']), 1)
        self.assertEqual(ATTEMPTS, [])


if __name__ == '__main__':
    with patch.object(subprocess, 'Popen', denied), patch.object(builtins, '__import__', imports):
        unittest.main()
