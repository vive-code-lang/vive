"""Exercise the checkout's package driver in isolated Surface test projects."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]


@contextmanager
def workspace(fixtures=None, *names):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for name in names:
            shutil.copytree(fixtures / name, root / name)
        yield root


class PackageCase(unittest.TestCase):
    def invoke(self, root, action, package, *options, expected=0):
        run = subprocess.run(
            [ROOT / 'vive', 'package', action, package, '--cache', root / 'cache',
             '--cc', '/usr/bin/cc', *options],
            env=dict(os.environ, VIVE_PACKAGE_CORE=str(ROOT / 'core/.lake/build/bin/packageCore')),
            capture_output=True, text=True, timeout=120)
        self.assertEqual(run.returncode, expected, f'{action} {package}\n{run.stdout}\n{run.stderr}')
        return json.loads(run.stdout) if expected == 0 else run.stderr
