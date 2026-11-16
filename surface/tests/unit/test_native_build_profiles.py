"""Exercise Surface's native compiler arguments and atomic publication."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from surface.tools.native_frontend import BINARY


class BuildProfiles(unittest.TestCase):
    def exercise(self, level, *, fail=False):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'main.vive'
            source.write_text('module entry; pub run()->Bool {return true;}')
            output = root / 'program'
            output.write_bytes(b'old artifact')
            output.chmod(0o751)
            recorder = root / 'record-cc'
            argv = root / 'cc-arguments.json'
            recorder.write_text(
                '#!' + sys.executable + '\n'
                'import json, os, pathlib, sys\n'
                'args = sys.argv[1:]\n'
                'pathlib.Path(os.environ["ARGUMENTS"]).write_text(json.dumps(args))\n'
                'if os.environ["FAIL_CC"] == "yes": sys.exit(19)\n'
                'pathlib.Path(args[args.index("-o") + 1]).write_bytes(b"new artifact")\n')
            recorder.chmod(0o755)
            run = subprocess.run([BINARY, 'build', source, '--entry', 'run', '--inputs', '[]',
                                  '--opt', level, '--output', output], text=True, capture_output=True,
                                 env=dict(os.environ, CC=str(recorder), ARGUMENTS=str(argv),
                                          FAIL_CC='yes' if fail else 'no'))
            if fail:
                self.assertNotEqual(run.returncode, 0)
                self.assertEqual(output.read_bytes(), b'old artifact')
                self.assertEqual(output.stat().st_mode & 0o777, 0o751)
            else:
                self.assertEqual(run.returncode, 0, run.stderr or run.stdout)
                self.assertEqual(output.read_bytes(), b'new artifact')
                self.assertTrue(os.access(output, os.X_OK))
            return json.loads(argv.read_text())

    def test_scalar_and_size_profiles_reach_the_native_compiler(self):
        size_flags = {'-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections', '-Wl,-dead_strip'}
        for level in ('0', '2', 's'):
            with self.subTest(level=level):
                args = self.exercise(level)
                self.assertIn('-O' + level, args)
                self.assertTrue(any(a.endswith('/runtime/runtime.c') for a in args))
                if level != 's':
                    self.assertFalse(size_flags.intersection(args))
                else:
                    wanted = {'-Wl,-dead_strip'} if sys.platform == 'darwin' else size_flags - {'-Wl,-dead_strip'}
                    self.assertEqual(size_flags.intersection(args), wanted)

    def test_compile_or_link_failure_preserves_existing_bytes_and_mode(self):
        for level in ('0', '2', 's'):
            with self.subTest(level=level):
                self.exercise(level, fail=True)


if __name__ == '__main__':
    unittest.main()
