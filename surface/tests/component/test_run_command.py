"""Reference execution and publication of fixed-input programs."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
SUM = ROOT / 'surface/spec/examples/sum.vive'


class RunCommand(unittest.TestCase):
    def test_reference_with_no_scratch_directory(self):
        with tempfile.TemporaryDirectory() as cwd:
            env = dict(os.environ, TMPDIR=str(Path(cwd) / 'missing'))
            for source, entry, inputs, value in (
                (SUM, 'sum_to', ['11'], 66),
                (ROOT / 'examples/stdlib/search.vive', 'run', ['span:1,3,6', '3'],
                 {'tag': 'Bounds', 'payload': [1, 2]}),
            ):
                out = subprocess.check_output(
                    [ROOT / 'vive', 'run', source, '--entry', entry, '--inputs', *inputs],
                    cwd=cwd, env=env)
                self.assertEqual(json.loads(out), dict(status='ok', value=value))

    def test_run_can_still_emit_the_bound_source_map(self):
        with tempfile.TemporaryDirectory() as cwd:
            maps = []
            for op in ('emit-core', 'run'):
                path = Path(cwd) / (op + '.json')
                subprocess.check_output([ROOT / 'vive', op, SUM, '--entry', 'sum_to',
                                         '--inputs', '10', '--map', path])
                maps.append(json.loads(path.read_text()))
            self.assertTrue(maps[0]['mappings'])
            self.assertEqual(*maps)

    def test_compiler_failure_preserves_the_destination(self):
        with tempfile.TemporaryDirectory() as cwd:
            target = Path(cwd) / 'program'
            target.write_bytes(b'previous build')
            result = subprocess.run(
                [ROOT / 'vive', 'build', SUM, '--entry', 'sum_to', '--inputs', '10', '-o', target],
                env=dict(os.environ, CC=str(Path(cwd) / 'missing')), capture_output=True)
            self.assertEqual(result.returncode, 3, result.stderr)
            self.assertEqual(target.read_bytes(), b'previous build')
            self.assertEqual(list(Path(cwd).iterdir()), [target])
